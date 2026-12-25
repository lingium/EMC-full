module

public import EMCProof.Jet.Account
public meta import EMCProof.Jet.Account

@[expose] public section

/-! Reuse the precise coordinate bounds of each parameter range. -/
open Erdos1020 Erdos1020.Domains Erdos1020.Symbolic Erdos1020.Slice.Traces.Moments
open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
open Sparse

inductive Tier where
  | few | line | midLine | far | corner | midCorner

def tier (a : Wire.Area) (z : Region) : Tier :=
  match a with
  | .four => .few
  | .corner => match z with
    | .middle => .midCorner
    | .far => .far
    | _ => .corner
  | _ => match z with
    | .middle => .midLine
    | .far => .far
    | _ => .line

def price (a : Tier) (i j k l p q : ℕ) :=
  match a with
  | .few => i
  | .line => j
  | .midLine => k
  | .far => l
  | .corner => p
  | .midCorner => q

abbrev LinePrices := Receipt × ℕ × ℕ × ℕ × ℕ × ℕ
meta def feesAt (z : Region) : List LinePrices :=
  let cells s t := (ordered (receipts s 24 (if marked z then z else t))).map Prod.snd
  (ordered (receipts 2 24 z)).zip <| (cells 4 .low).zip <| (cells 4 .middle).zip <|
    (cells 4 .far).zip <| (cells 24 .low).zip (cells 24 .middle)

namespace Builder
open Lean Elab Command
elab "assembleFees " constant:ident idx:num : command => do
  let some region := Point.zones[idx.getNat]? | throwError "bad region"
  let nat := mkConst ``Nat
  let u := mkApp (mkConst ``List [.zero]) nat
  let slot := mkApp2 (mkConst ``Prod.mk [.zero,.zero]) u nat
  let ty := mkApp2 (mkConst ``Prod [.zero,.zero]) u nat
  let area := mkConst ``Tier
  let body := Collect.list ty <| (feesAt region).map fun ((w,i),j,k,l,p,q) =>
    mkApp2 slot (Collect.list nat (w.map mkRawNatLit))
      (mkApp7 (mkConst ``price) (mkBVar 0) (mkRawNatLit i) (mkRawNatLit j) (mkRawNatLit k)
        (mkRawNatLit l) (mkRawNatLit p) (mkRawNatLit q))
  liftCoreM <| addDecl (forceExpose := true) <| .defnDecl {
    name := (← getCurrNamespace) ++ constant.getId, levelParams := []
    type := mkForall .anonymous .default area (mkApp (mkConst ``List [.zero]) (mkConst ``Sparse.Receipt))
    value := mkLambda `a .default area body, hints := .regular 1, safety := .safe
  }
end Builder
set_option maxRecDepth 64000
set_option maxHeartbeats 64000000
assembleFees basicPrices 0
assembleFees markedPrices 3

noncomputable def tariff (b : Bool) : Tier → List Receipt :=
  if b then markedPrices else basicPrices

theorem alignment (a : Tier) (b : Bool) :
    (tariff b a).map Prod.fst = (selected b).map Prod.fst := by
  cases b <;> code_refl

theorem small {z : Region} (hz : z ≠ .high) :
    ordered (receipts 2 24 z) = tariff (marked z) (tier .four z) := by
  cases z <;> first | exact (hz rfl).elim | code_refl

theorem grid {z : Region} (hz : z ≠ .high) :
    ordered (receipts 4 24 z) = tariff (marked z) (tier .x z) := by
  cases z <;> first | exact (hz rfl).elim | code_refl

theorem corner {z : Region} (hz : z ≠ .high) :
    ordered (receipts 24 24 z) = tariff (marked z) (tier .corner z) := by
  cases z <;> first | exact (hz rfl).elim | code_refl

theorem tariffs {s k : ℕ} {z : Region} (hz : z ≠ .high) :
    ordered (receipts s k z) = tariff (marked z) (tier (Wire.area s k) z) := by
  by_cases little : s ≤ 3
  · rw [(Wire.area_four (r := k)).mpr little,Fast.receipts_at (p := 2) (q := 24) z (by omega) (by omega)]
    exact small hz
  by_cases big : 24 ≤ s ∧ 24 ≤ k
  · rw [Wire.area_corner.mpr (by omega),Fast.receipts_at (p := 24) (q := 24) z
      (by omega) (by omega)]
    exact corner hz
  rw [Fast.receipts_at (p := 4) (q := 24) z (by omega) (by omega),grid hz]
  unfold Wire.area
  split_ifs <;> first | rfl | omega

theorem tight {t : At} {s k : ℕ} {z : Region} {p : Factors Box} {r : Factors ℝ} {f : Key → ℝ}
    (a : Prices) (hs : 2 ≤ s) (hk : 3 ≤ k) (hz : z ≠ .high)
    (fit : Suitable t.d) (pr : Prices.Ok t a s k) (g : Encoded t p r)
    (ok : (account t.d (inputs t.d a) (params t.d a (Wire.area s k) z) p
      (tariff (marked z) (tier (Wire.area s k) z)) (Sparse.selected (marked z))).passes = true)
    (h : BoundedRows s k z (cells s z f)) : False := by
  have b := ordered_bound (bound h)
  rw [tariffs hz] at b
  exact (Box.Cost.negative ok (account_ok (priceInputs fit pr hs hk z) g _ _ b
    (alignment _ _))).not_ge (g.expected hs hk h)

end EMCProof.Jet
