module

public import EMCProof.Range.IGridYPlain1
public import EMCProof.Range.IGridYMarked5
public import EMCProof.Range.IMixedPlain0
public import EMCProof.Jet.Family

@[expose] public section

open Erdos1020.Domains
namespace EMCProof.Jet.Cover
set_option maxRecDepth 64000
set_option maxHeartbeats 140000000

theorem fewILow : Ruling .low ⟨2,7⟩ ⟨9,23⟩ :=
  (Ruling.splitX (a := 2) (b := 7) (c := 4) (Ruling.splitX (a := 2) (b := 4) (c := 2) (Ruling.splitY (a := 9) (b := 23) (c := 13) Low2_2_9_13 Low2_2_14_23) (Ruling.splitX (a := 3) (b := 4) (c := 3) Low3_3_9_23 Low4_4_9_23)) (Ruling.splitX (a := 5) (b := 7) (c := 5) Low5_5_9_23 (Ruling.splitX (a := 6) (b := 7) (c := 6) Low6_6_9_23 Low7_7_9_23)))

theorem fewIMiddle : Ruling .middle ⟨2,7⟩ ⟨9,23⟩ :=
  (Ruling.splitX (a := 2) (b := 7) (c := 4) (Ruling.splitX (a := 2) (b := 4) (c := 2) Middle2_2_9_23 (Ruling.splitX (a := 3) (b := 4) (c := 3) (Ruling.splitY (a := 9) (b := 23) (c := 13) Middle3_3_9_13 Middle3_3_14_23) (Ruling.splitY (a := 9) (b := 23) (c := 13) Middle4_4_9_13 Middle4_4_14_23))) (Ruling.splitX (a := 5) (b := 7) (c := 5) Middle5_5_9_23 (Ruling.splitX (a := 6) (b := 7) (c := 6) Middle6_6_9_23 Middle7_7_9_23)))

theorem fewIFar : Ruling .far ⟨2,7⟩ ⟨9,23⟩ :=
  (Ruling.splitX (a := 2) (b := 7) (c := 4) (Ruling.splitX (a := 2) (b := 4) (c := 2) Far2_2_9_23 (Ruling.splitX (a := 3) (b := 4) (c := 3) Far3_3_9_23 Far4_4_9_23)) (Ruling.splitX (a := 5) (b := 7) (c := 5) Far5_5_9_23 (Ruling.splitX (a := 6) (b := 7) (c := 6) Far6_6_9_23 Far7_7_9_23)))

theorem fewISmall : Ruling .small ⟨2,7⟩ ⟨9,23⟩ :=
  (Ruling.splitX (a := 2) (b := 7) (c := 4) (Ruling.splitX (a := 2) (b := 4) (c := 2) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small2_2_9_13 Small2_2_14_23) (Ruling.splitX (a := 3) (b := 4) (c := 3) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small3_3_9_13 Small3_3_14_23) Small4_4_9_23)) (Ruling.splitX (a := 5) (b := 7) (c := 5) Small5_5_9_23 (Ruling.splitX (a := 6) (b := 7) (c := 6) Small6_6_9_23 Small7_7_9_23)))

theorem fewILarge : Ruling .large ⟨2,7⟩ ⟨9,23⟩ :=
  (Ruling.splitX (a := 2) (b := 7) (c := 4) (Ruling.splitX (a := 2) (b := 4) (c := 2) (Ruling.splitY (a := 9) (b := 23) (c := 13) Large2_2_9_13 Large2_2_14_23) (Ruling.splitX (a := 3) (b := 4) (c := 3) (Ruling.splitY (a := 9) (b := 23) (c := 13) Large3_3_9_13 Large3_3_14_23) Large4_4_9_23)) (Ruling.splitX (a := 5) (b := 7) (c := 5) Large5_5_9_23 (Ruling.splitX (a := 6) (b := 7) (c := 6) Large6_6_9_23 Large7_7_9_23)))

theorem fewI : Complete ⟨2,7⟩ ⟨9,23⟩ :=
  five (by decide) fewILow fewIMiddle fewIFar fewISmall fewILarge

theorem broadILow : Ruling .low ⟨8,23⟩ ⟨9,23⟩ :=
  (Ruling.splitX (a := 8) (b := 23) (c := 17) (Ruling.splitX (a := 8) (b := 17) (c := 14) (Ruling.splitX (a := 8) (b := 14) (c := 8) Low8_8_9_23 (Ruling.splitX (a := 9) (b := 14) (c := 13) (Ruling.splitY (a := 9) (b := 23) (c := 13) Low9_13_9_13 Low9_13_14_23) Low14_14_9_23)) (Ruling.splitX (a := 15) (b := 17) (c := 15) Low15_15_9_23 (Ruling.splitX (a := 16) (b := 17) (c := 16) Low16_16_9_23 Low17_17_9_23))) (Ruling.splitX (a := 18) (b := 23) (c := 20) (Ruling.splitX (a := 18) (b := 20) (c := 18) Low18_18_9_23 (Ruling.splitX (a := 19) (b := 20) (c := 19) Low19_19_9_23 Low20_20_9_23)) (Ruling.splitX (a := 21) (b := 23) (c := 21) Low21_21_9_23 (Ruling.splitX (a := 22) (b := 23) (c := 22) Low22_22_9_23 Low23_23_9_23))))

theorem broadIMiddle : Ruling .middle ⟨8,23⟩ ⟨9,23⟩ :=
  (Ruling.splitX (a := 8) (b := 23) (c := 8) Middle8_8_9_23 (Ruling.splitX (a := 9) (b := 23) (c := 13) (Ruling.splitY (a := 9) (b := 23) (c := 13) Middle9_13_9_13 Middle9_13_14_23) (Ruling.splitY (a := 9) (b := 23) (c := 14) Middle14_23_9_14 Middle14_23_15_23)))

theorem broadISmall : Ruling .small ⟨8,23⟩ ⟨9,23⟩ :=
  (Ruling.splitX (a := 8) (b := 23) (c := 15) (Ruling.splitX (a := 8) (b := 15) (c := 11) (Ruling.splitX (a := 8) (b := 11) (c := 9) (Ruling.splitX (a := 8) (b := 9) (c := 8) Small8_8_9_23 (Ruling.splitY (a := 9) (b := 23) (c := 13) Small9_9_9_13 Small9_9_14_23)) (Ruling.splitX (a := 10) (b := 11) (c := 10) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small10_10_9_13 Small10_10_14_23) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small11_11_9_13 Small11_11_14_23))) (Ruling.splitX (a := 12) (b := 15) (c := 13) (Ruling.splitX (a := 12) (b := 13) (c := 12) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small12_12_9_13 Small12_12_14_23) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small13_13_9_13 Small13_13_14_23)) (Ruling.splitX (a := 14) (b := 15) (c := 14) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small14_14_9_13 Small14_14_14_23) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small15_15_9_13 Small15_15_14_23)))) (Ruling.splitX (a := 16) (b := 23) (c := 19) (Ruling.splitX (a := 16) (b := 19) (c := 17) (Ruling.splitX (a := 16) (b := 17) (c := 16) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small16_16_9_13 Small16_16_14_23) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small17_17_9_13 Small17_17_14_23)) (Ruling.splitX (a := 18) (b := 19) (c := 18) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small18_18_9_13 Small18_18_14_23) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small19_19_9_13 Small19_19_14_23))) (Ruling.splitX (a := 20) (b := 23) (c := 21) (Ruling.splitX (a := 20) (b := 21) (c := 20) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small20_20_9_13 Small20_20_14_23) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small21_21_9_13 Small21_21_14_23)) (Ruling.splitX (a := 22) (b := 23) (c := 22) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small22_22_9_13 Small22_22_14_23) (Ruling.splitY (a := 9) (b := 23) (c := 13) Small23_23_9_13 Small23_23_14_23)))))

theorem broadILarge : Ruling .large ⟨8,23⟩ ⟨9,23⟩ :=
  (Ruling.splitX (a := 8) (b := 23) (c := 15) (Ruling.splitX (a := 8) (b := 15) (c := 11) (Ruling.splitX (a := 8) (b := 11) (c := 9) (Ruling.splitX (a := 8) (b := 9) (c := 8) Large8_8_9_23 Large9_9_9_23) (Ruling.splitX (a := 10) (b := 11) (c := 10) Large10_10_9_23 Large11_11_9_23)) (Ruling.splitX (a := 12) (b := 15) (c := 13) (Ruling.splitX (a := 12) (b := 13) (c := 12) Large12_12_9_23 Large13_13_9_23) (Ruling.splitX (a := 14) (b := 15) (c := 14) Large14_14_9_23 Large15_15_9_23))) (Ruling.splitX (a := 16) (b := 23) (c := 19) (Ruling.splitX (a := 16) (b := 19) (c := 17) (Ruling.splitX (a := 16) (b := 17) (c := 16) Large16_16_9_23 Large17_17_9_23) (Ruling.splitX (a := 18) (b := 19) (c := 18) Large18_18_9_23 Large19_19_9_23)) (Ruling.splitX (a := 20) (b := 23) (c := 21) (Ruling.splitX (a := 20) (b := 21) (c := 20) Large20_20_9_23 Large21_21_9_23) (Ruling.splitX (a := 22) (b := 23) (c := 22) Large22_22_9_23 Large23_23_9_23))))

theorem broadI : Complete ⟨8,23⟩ ⟨9,23⟩ :=
  four (by decide) (by decide) broadILow broadIMiddle broadISmall broadILarge

theorem allI : Interior := by
  intro s lo hi m k sm i
  have e : m = s := Band.fixed (by omega) sm
  subst m
  by_cases b : s ≤ 7
  · exact fewI s k ⟨lo,Or.inr b⟩ i
  exact broadI s k ⟨by change 8 ≤ s; omega,Or.inr hi⟩ i

end EMCProof.Jet.Cover
