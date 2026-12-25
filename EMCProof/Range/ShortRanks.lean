module

public import EMCProof.Range.DPlain0
public import EMCProof.Range.DMarked0
public import EMCProof.Range.SPlain2
public import EMCProof.Range.SMarked3
public import EMCProof.Jet.Family

@[expose] public section

open Erdos1020.Domains
namespace EMCProof.Jet.Cover
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000

theorem D2Low : Ruling .low (.point 2) ⟨4,8⟩ :=
  (Ruling.splitY (a := 4) (b := 8) (c := 5) Low2_2_4_5 Low2_2_6_8)

theorem D2Middle : Ruling .middle (.point 2) ⟨4,8⟩ :=
  (Ruling.splitY (a := 4) (b := 8) (c := 5) (Ruling.splitY (a := 4) (b := 5) (c := 4) Middle2_2_4_4 Middle2_2_5_5) Middle2_2_6_8)

theorem D2Far : Ruling .far (.point 2) ⟨4,8⟩ :=
  (Ruling.splitY (a := 4) (b := 8) (c := 5) Far2_2_4_5 Far2_2_6_8)

theorem D2Small : Ruling .small (.point 2) ⟨4,8⟩ :=
  (Ruling.splitY (a := 4) (b := 8) (c := 5) Small2_2_4_5 Small2_2_6_8)

theorem D2Large : Ruling .large (.point 2) ⟨4,8⟩ :=
  (Ruling.splitY (a := 4) (b := 8) (c := 5) Large2_2_4_5 Large2_2_6_8)

theorem D2 : Complete (.point 2) ⟨4,8⟩ :=
  five (by decide) D2Low D2Middle D2Far D2Small D2Large

theorem D3Low : Ruling .low (.point 3) ⟨3,8⟩ :=
  (Ruling.splitY (a := 3) (b := 8) (c := 4) (Ruling.splitY (a := 3) (b := 4) (c := 3) Low3_3_3_3 Low3_3_4_4) Low3_3_5_8)

theorem D3Middle : Ruling .middle (.point 3) ⟨3,8⟩ :=
  (Ruling.splitY (a := 3) (b := 8) (c := 4) (Ruling.splitY (a := 3) (b := 4) (c := 3) Middle3_3_3_3 Middle3_3_4_4) Middle3_3_5_8)

theorem D3Far : Ruling .far (.point 3) ⟨3,8⟩ :=
  (Ruling.splitY (a := 3) (b := 8) (c := 4) (Ruling.splitY (a := 3) (b := 4) (c := 3) Far3_3_3_3 Far3_3_4_4) Far3_3_5_8)

theorem D3Small : Ruling .small (.point 3) ⟨3,8⟩ :=
  (Ruling.splitY (a := 3) (b := 8) (c := 4) (Ruling.splitY (a := 3) (b := 4) (c := 3) Small3_3_3_3 Small3_3_4_4) (Ruling.splitY (a := 5) (b := 8) (c := 6) Small3_3_5_6 Small3_3_7_8))

theorem D3Large : Ruling .large (.point 3) ⟨3,8⟩ :=
  (Ruling.splitY (a := 3) (b := 8) (c := 4) (Ruling.splitY (a := 3) (b := 4) (c := 3) Large3_3_3_3 Large3_3_4_4) Large3_3_5_8)

theorem D3 : Complete (.point 3) ⟨3,8⟩ :=
  five (by decide) D3Low D3Middle D3Far D3Small D3Large

theorem S3Low : Ruling .low ⟨4,23⟩ (.point 3) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Low4_5_3_3 (Ruling.splitX (a := 6) (b := 7) (c := 6) Low6_6_3_3 Low7_7_3_3)) Low8_23_3_3)

theorem S3Middle : Ruling .middle ⟨4,23⟩ (.point 3) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Middle4_5_3_3 Middle6_7_3_3) (Ruling.splitX (a := 8) (b := 23) (c := 12) Middle8_12_3_3 Middle13_23_3_3))

theorem S3Far : Ruling .far ⟨4,7⟩ (.point 3) :=
  (Ruling.splitX (a := 4) (b := 7) (c := 5) Far4_5_3_3 Far6_7_3_3)

theorem S3Small : Ruling .small ⟨4,23⟩ (.point 3) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) Small4_7_3_3 (Ruling.splitX (a := 8) (b := 23) (c := 12) Small8_12_3_3 Small13_23_3_3))

theorem S3Large : Ruling .large ⟨4,23⟩ (.point 3) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Large4_5_3_3 Large6_7_3_3) (Ruling.splitX (a := 8) (b := 23) (c := 12) Large8_12_3_3 Large13_23_3_3))

theorem S3 : Complete ⟨4,23⟩ (.point 3) :=
  shortStrip S3Low S3Middle S3Far S3Small S3Large

theorem S4Low : Ruling .low ⟨4,23⟩ (.point 4) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Low4_5_4_4 Low6_7_4_4) (Ruling.splitX (a := 8) (b := 23) (c := 12) Low8_12_4_4 Low13_23_4_4))

theorem S4Middle : Ruling .middle ⟨4,23⟩ (.point 4) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Middle4_5_4_4 Middle6_7_4_4) (Ruling.splitX (a := 8) (b := 23) (c := 12) Middle8_12_4_4 Middle13_23_4_4))

theorem S4Far : Ruling .far ⟨4,7⟩ (.point 4) :=
  (Ruling.splitX (a := 4) (b := 7) (c := 5) Far4_5_4_4 Far6_7_4_4)

theorem S4Small : Ruling .small ⟨4,23⟩ (.point 4) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) Small4_7_4_4 (Ruling.splitX (a := 8) (b := 23) (c := 12) Small8_12_4_4 Small13_23_4_4))

theorem S4Large : Ruling .large ⟨4,23⟩ (.point 4) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) Large4_7_4_4 (Ruling.splitX (a := 8) (b := 23) (c := 12) Large8_12_4_4 Large13_23_4_4))

theorem S4 : Complete ⟨4,23⟩ (.point 4) :=
  shortStrip S4Low S4Middle S4Far S4Small S4Large

theorem S5Low : Ruling .low ⟨4,23⟩ (.point 5) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Low4_5_5_5 Low6_7_5_5) (Ruling.splitX (a := 8) (b := 23) (c := 14) Low8_14_5_5 Low15_23_5_5))

theorem S5Middle : Ruling .middle ⟨4,23⟩ (.point 5) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Middle4_5_5_5 Middle6_7_5_5) (Ruling.splitX (a := 8) (b := 23) (c := 14) Middle8_14_5_5 Middle15_23_5_5))

theorem S5Far : Ruling .far ⟨4,7⟩ (.point 5) :=
  Far4_7_5_5

theorem S5Small : Ruling .small ⟨4,23⟩ (.point 5) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Small4_5_5_5 Small6_7_5_5) (Ruling.splitX (a := 8) (b := 23) (c := 14) Small8_14_5_5 Small15_23_5_5))

theorem S5Large : Ruling .large ⟨4,23⟩ (.point 5) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) Large4_7_5_5 (Ruling.splitX (a := 8) (b := 23) (c := 14) Large8_14_5_5 Large15_23_5_5))

theorem S5 : Complete ⟨4,23⟩ (.point 5) :=
  shortStrip S5Low S5Middle S5Far S5Small S5Large

theorem S6Low : Ruling .low ⟨4,23⟩ (.point 6) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Low4_5_6_6 Low6_7_6_6) (Ruling.splitX (a := 8) (b := 23) (c := 14) Low8_14_6_6 Low15_23_6_6))

theorem S6Middle : Ruling .middle ⟨4,23⟩ (.point 6) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Middle4_5_6_6 Middle6_7_6_6) (Ruling.splitX (a := 8) (b := 23) (c := 14) Middle8_14_6_6 Middle15_23_6_6))

theorem S6Far : Ruling .far ⟨4,7⟩ (.point 6) :=
  Far4_7_6_6

theorem S6Small : Ruling .small ⟨4,23⟩ (.point 6) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Small4_5_6_6 Small6_7_6_6) (Ruling.splitX (a := 8) (b := 23) (c := 14) Small8_14_6_6 Small15_23_6_6))

theorem S6Large : Ruling .large ⟨4,23⟩ (.point 6) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) Large4_7_6_6 (Ruling.splitX (a := 8) (b := 23) (c := 14) Large8_14_6_6 Large15_23_6_6))

theorem S6 : Complete ⟨4,23⟩ (.point 6) :=
  shortStrip S6Low S6Middle S6Far S6Small S6Large

theorem S7Low : Ruling .low ⟨4,23⟩ (.point 7) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Low4_5_7_7 Low6_7_7_7) (Ruling.splitX (a := 8) (b := 23) (c := 14) Low8_14_7_7 Low15_23_7_7))

theorem S7Middle : Ruling .middle ⟨4,23⟩ (.point 7) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) Middle4_7_7_7 (Ruling.splitX (a := 8) (b := 23) (c := 14) Middle8_14_7_7 Middle15_23_7_7))

theorem S7Far : Ruling .far ⟨4,7⟩ (.point 7) :=
  Far4_7_7_7

theorem S7Small : Ruling .small ⟨4,23⟩ (.point 7) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Small4_5_7_7 Small6_7_7_7) (Ruling.splitX (a := 8) (b := 23) (c := 14) Small8_14_7_7 Small15_23_7_7))

theorem S7Large : Ruling .large ⟨4,23⟩ (.point 7) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) Large4_7_7_7 (Ruling.splitX (a := 8) (b := 23) (c := 14) Large8_14_7_7 Large15_23_7_7))

theorem S7 : Complete ⟨4,23⟩ (.point 7) :=
  shortStrip S7Low S7Middle S7Far S7Small S7Large

theorem S8Low : Ruling .low ⟨4,23⟩ (.point 8) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Low4_5_8_8 Low6_7_8_8) (Ruling.splitX (a := 8) (b := 23) (c := 14) Low8_14_8_8 Low15_23_8_8))

theorem S8Middle : Ruling .middle ⟨4,23⟩ (.point 8) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) Middle4_7_8_8 (Ruling.splitX (a := 8) (b := 23) (c := 14) Middle8_14_8_8 Middle15_23_8_8))

theorem S8Far : Ruling .far ⟨4,7⟩ (.point 8) :=
  Far4_7_8_8

theorem S8Small : Ruling .small ⟨4,23⟩ (.point 8) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) (Ruling.splitX (a := 4) (b := 7) (c := 5) Small4_5_8_8 Small6_7_8_8) (Ruling.splitX (a := 8) (b := 23) (c := 14) Small8_14_8_8 Small15_23_8_8))

theorem S8Large : Ruling .large ⟨4,23⟩ (.point 8) :=
  (Ruling.splitX (a := 4) (b := 23) (c := 7) Large4_7_8_8 (Ruling.splitX (a := 8) (b := 23) (c := 14) Large8_14_8_8 Large15_23_8_8))

theorem S8 : Complete ⟨4,23⟩ (.point 8) :=
  shortStrip S8Low S8Middle S8Far S8Small S8Large

theorem allS : ShortRanks := by
  intro k p q
  interval_cases k
  · exact S3
  · exact S4
  · exact S5
  · exact S6
  · exact S7
  · exact S8

end EMCProof.Jet.Cover
