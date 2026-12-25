module

public import EMCProof.BankPage17
public import EMCProof.BankPage37
public import EMCProof.BankPage57
public import EMCProof.BankPage77
public import EMCProof.BankPage97
public import EMCProof.BankPage117
public import EMCProof.BankPage137
public import EMCProof.BankPage148

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem bank0 : build ops draft0 = store0 :=
  push emptyStore emptyScript w0 page0 bank_zero page0_checked
theorem bank1 : build ops draft1 = store1 :=
  push store0 draft0 w1 page1 bank0 page1_checked
theorem bank2 : build ops draft2 = store2 :=
  push store1 draft1 w2 page2 bank1 page2_checked
theorem bank3 : build ops draft3 = store3 :=
  push store2 draft2 w3 page3 bank2 page3_checked
theorem bank4 : build ops draft4 = store4 :=
  push store3 draft3 w4 page4 bank3 page4_checked
theorem bank5 : build ops draft5 = store5 :=
  push store4 draft4 w5 page5 bank4 page5_checked
theorem bank6 : build ops draft6 = store6 :=
  push store5 draft5 w6 page6 bank5 page6_checked
theorem bank7 : build ops draft7 = store7 :=
  push store6 draft6 w7 page7 bank6 page7_checked
theorem bank8 : build ops draft8 = store8 :=
  push store7 draft7 w8 page8 bank7 page8_checked
theorem bank9 : build ops draft9 = store9 :=
  push store8 draft8 w9 page9 bank8 page9_checked
theorem bank10 : build ops draft10 = store10 :=
  push store9 draft9 w10 page10 bank9 page10_checked
theorem bank11 : build ops draft11 = store11 :=
  push store10 draft10 w11 page11 bank10 page11_checked
theorem bank12 : build ops draft12 = store12 :=
  push store11 draft11 w12 page12 bank11 page12_checked
theorem bank13 : build ops draft13 = store13 :=
  push store12 draft12 w13 page13 bank12 page13_checked
theorem bank14 : build ops draft14 = store14 :=
  push store13 draft13 w14 page14 bank13 page14_checked
theorem bank15 : build ops draft15 = store15 :=
  push store14 draft14 w15 page15 bank14 page15_checked
theorem bank16 : build ops draft16 = store16 :=
  push store15 draft15 w16 page16 bank15 page16_checked
theorem bank17 : build ops draft17 = store17 :=
  push store16 draft16 w17 page17 bank16 page17_checked
theorem bank18 : build ops draft18 = store18 :=
  push store17 draft17 w18 page18 bank17 page18_checked
theorem bank19 : build ops draft19 = store19 :=
  push store18 draft18 w19 page19 bank18 page19_checked
theorem bank20 : build ops draft20 = store20 :=
  push store19 draft19 w20 page20 bank19 page20_checked
theorem bank21 : build ops draft21 = store21 :=
  push store20 draft20 w21 page21 bank20 page21_checked
theorem bank22 : build ops draft22 = store22 :=
  push store21 draft21 w22 page22 bank21 page22_checked
theorem bank23 : build ops draft23 = store23 :=
  push store22 draft22 w23 page23 bank22 page23_checked
theorem bank24 : build ops draft24 = store24 :=
  push store23 draft23 w24 page24 bank23 page24_checked
theorem bank25 : build ops draft25 = store25 :=
  push store24 draft24 w25 page25 bank24 page25_checked
theorem bank26 : build ops draft26 = store26 :=
  push store25 draft25 w26 page26 bank25 page26_checked
theorem bank27 : build ops draft27 = store27 :=
  push store26 draft26 w27 page27 bank26 page27_checked
theorem bank28 : build ops draft28 = store28 :=
  push store27 draft27 w28 page28 bank27 page28_checked
theorem bank29 : build ops draft29 = store29 :=
  push store28 draft28 w29 page29 bank28 page29_checked
theorem bank30 : build ops draft30 = store30 :=
  push store29 draft29 w30 page30 bank29 page30_checked
theorem bank31 : build ops draft31 = store31 :=
  push store30 draft30 w31 page31 bank30 page31_checked
theorem bank32 : build ops draft32 = store32 :=
  push store31 draft31 w32 page32 bank31 page32_checked
theorem bank33 : build ops draft33 = store33 :=
  push store32 draft32 w33 page33 bank32 page33_checked
theorem bank34 : build ops draft34 = store34 :=
  push store33 draft33 w34 page34 bank33 page34_checked
theorem bank35 : build ops draft35 = store35 :=
  push store34 draft34 w35 page35 bank34 page35_checked
theorem bank36 : build ops draft36 = store36 :=
  push store35 draft35 w36 page36 bank35 page36_checked
theorem bank37 : build ops draft37 = store37 :=
  push store36 draft36 w37 page37 bank36 page37_checked
theorem bank38 : build ops draft38 = store38 :=
  push store37 draft37 w38 page38 bank37 page38_checked
theorem bank39 : build ops draft39 = store39 :=
  push store38 draft38 w39 page39 bank38 page39_checked
theorem bank40 : build ops draft40 = store40 :=
  push store39 draft39 w40 page40 bank39 page40_checked
theorem bank41 : build ops draft41 = store41 :=
  push store40 draft40 w41 page41 bank40 page41_checked
theorem bank42 : build ops draft42 = store42 :=
  push store41 draft41 w42 page42 bank41 page42_checked
theorem bank43 : build ops draft43 = store43 :=
  push store42 draft42 w43 page43 bank42 page43_checked
theorem bank44 : build ops draft44 = store44 :=
  push store43 draft43 w44 page44 bank43 page44_checked
theorem bank45 : build ops draft45 = store45 :=
  push store44 draft44 w45 page45 bank44 page45_checked
theorem bank46 : build ops draft46 = store46 :=
  push store45 draft45 w46 page46 bank45 page46_checked
theorem bank47 : build ops draft47 = store47 :=
  push store46 draft46 w47 page47 bank46 page47_checked
theorem bank48 : build ops draft48 = store48 :=
  push store47 draft47 w48 page48 bank47 page48_checked
theorem bank49 : build ops draft49 = store49 :=
  push store48 draft48 w49 page49 bank48 page49_checked
theorem bank50 : build ops draft50 = store50 :=
  push store49 draft49 w50 page50 bank49 page50_checked
theorem bank51 : build ops draft51 = store51 :=
  push store50 draft50 w51 page51 bank50 page51_checked
theorem bank52 : build ops draft52 = store52 :=
  push store51 draft51 w52 page52 bank51 page52_checked
theorem bank53 : build ops draft53 = store53 :=
  push store52 draft52 w53 page53 bank52 page53_checked
theorem bank54 : build ops draft54 = store54 :=
  push store53 draft53 w54 page54 bank53 page54_checked
theorem bank55 : build ops draft55 = store55 :=
  push store54 draft54 w55 page55 bank54 page55_checked
theorem bank56 : build ops draft56 = store56 :=
  push store55 draft55 w56 page56 bank55 page56_checked
theorem bank57 : build ops draft57 = store57 :=
  push store56 draft56 w57 page57 bank56 page57_checked
theorem bank58 : build ops draft58 = store58 :=
  push store57 draft57 w58 page58 bank57 page58_checked
theorem bank59 : build ops draft59 = store59 :=
  push store58 draft58 w59 page59 bank58 page59_checked
theorem bank60 : build ops draft60 = store60 :=
  push store59 draft59 w60 page60 bank59 page60_checked
theorem bank61 : build ops draft61 = store61 :=
  push store60 draft60 w61 page61 bank60 page61_checked
theorem bank62 : build ops draft62 = store62 :=
  push store61 draft61 w62 page62 bank61 page62_checked
theorem bank63 : build ops draft63 = store63 :=
  push store62 draft62 w63 page63 bank62 page63_checked
theorem bank64 : build ops draft64 = store64 :=
  push store63 draft63 w64 page64 bank63 page64_checked
theorem bank65 : build ops draft65 = store65 :=
  push store64 draft64 w65 page65 bank64 page65_checked
theorem bank66 : build ops draft66 = store66 :=
  push store65 draft65 w66 page66 bank65 page66_checked
theorem bank67 : build ops draft67 = store67 :=
  push store66 draft66 w67 page67 bank66 page67_checked
theorem bank68 : build ops draft68 = store68 :=
  push store67 draft67 w68 page68 bank67 page68_checked
theorem bank69 : build ops draft69 = store69 :=
  push store68 draft68 w69 page69 bank68 page69_checked
theorem bank70 : build ops draft70 = store70 :=
  push store69 draft69 w70 page70 bank69 page70_checked
theorem bank71 : build ops draft71 = store71 :=
  push store70 draft70 w71 page71 bank70 page71_checked
theorem bank72 : build ops draft72 = store72 :=
  push store71 draft71 w72 page72 bank71 page72_checked
theorem bank73 : build ops draft73 = store73 :=
  push store72 draft72 w73 page73 bank72 page73_checked
theorem bank74 : build ops draft74 = store74 :=
  push store73 draft73 w74 page74 bank73 page74_checked
theorem bank75 : build ops draft75 = store75 :=
  push store74 draft74 w75 page75 bank74 page75_checked
theorem bank76 : build ops draft76 = store76 :=
  push store75 draft75 w76 page76 bank75 page76_checked
theorem bank77 : build ops draft77 = store77 :=
  push store76 draft76 w77 page77 bank76 page77_checked
theorem bank78 : build ops draft78 = store78 :=
  push store77 draft77 w78 page78 bank77 page78_checked
theorem bank79 : build ops draft79 = store79 :=
  push store78 draft78 w79 page79 bank78 page79_checked
theorem bank80 : build ops draft80 = store80 :=
  push store79 draft79 w80 page80 bank79 page80_checked
theorem bank81 : build ops draft81 = store81 :=
  push store80 draft80 w81 page81 bank80 page81_checked
theorem bank82 : build ops draft82 = store82 :=
  push store81 draft81 w82 page82 bank81 page82_checked
theorem bank83 : build ops draft83 = store83 :=
  push store82 draft82 w83 page83 bank82 page83_checked
theorem bank84 : build ops draft84 = store84 :=
  push store83 draft83 w84 page84 bank83 page84_checked
theorem bank85 : build ops draft85 = store85 :=
  push store84 draft84 w85 page85 bank84 page85_checked
theorem bank86 : build ops draft86 = store86 :=
  push store85 draft85 w86 page86 bank85 page86_checked
theorem bank87 : build ops draft87 = store87 :=
  push store86 draft86 w87 page87 bank86 page87_checked
theorem bank88 : build ops draft88 = store88 :=
  push store87 draft87 w88 page88 bank87 page88_checked
theorem bank89 : build ops draft89 = store89 :=
  push store88 draft88 w89 page89 bank88 page89_checked
theorem bank90 : build ops draft90 = store90 :=
  push store89 draft89 w90 page90 bank89 page90_checked
theorem bank91 : build ops draft91 = store91 :=
  push store90 draft90 w91 page91 bank90 page91_checked
theorem bank92 : build ops draft92 = store92 :=
  push store91 draft91 w92 page92 bank91 page92_checked
theorem bank93 : build ops draft93 = store93 :=
  push store92 draft92 w93 page93 bank92 page93_checked
theorem bank94 : build ops draft94 = store94 :=
  push store93 draft93 w94 page94 bank93 page94_checked
theorem bank95 : build ops draft95 = store95 :=
  push store94 draft94 w95 page95 bank94 page95_checked
theorem bank96 : build ops draft96 = store96 :=
  push store95 draft95 w96 page96 bank95 page96_checked
theorem bank97 : build ops draft97 = store97 :=
  push store96 draft96 w97 page97 bank96 page97_checked
theorem bank98 : build ops draft98 = store98 :=
  push store97 draft97 w98 page98 bank97 page98_checked
theorem bank99 : build ops draft99 = store99 :=
  push store98 draft98 w99 page99 bank98 page99_checked
theorem bank100 : build ops draft100 = store100 :=
  push store99 draft99 w100 page100 bank99 page100_checked
theorem bank101 : build ops draft101 = store101 :=
  push store100 draft100 w101 page101 bank100 page101_checked
theorem bank102 : build ops draft102 = store102 :=
  push store101 draft101 w102 page102 bank101 page102_checked
theorem bank103 : build ops draft103 = store103 :=
  push store102 draft102 w103 page103 bank102 page103_checked
theorem bank104 : build ops draft104 = store104 :=
  push store103 draft103 w104 page104 bank103 page104_checked
theorem bank105 : build ops draft105 = store105 :=
  push store104 draft104 w105 page105 bank104 page105_checked
theorem bank106 : build ops draft106 = store106 :=
  push store105 draft105 w106 page106 bank105 page106_checked
theorem bank107 : build ops draft107 = store107 :=
  push store106 draft106 w107 page107 bank106 page107_checked
theorem bank108 : build ops draft108 = store108 :=
  push store107 draft107 w108 page108 bank107 page108_checked
theorem bank109 : build ops draft109 = store109 :=
  push store108 draft108 w109 page109 bank108 page109_checked
theorem bank110 : build ops draft110 = store110 :=
  push store109 draft109 w110 page110 bank109 page110_checked
theorem bank111 : build ops draft111 = store111 :=
  push store110 draft110 w111 page111 bank110 page111_checked
theorem bank112 : build ops draft112 = store112 :=
  push store111 draft111 w112 page112 bank111 page112_checked
theorem bank113 : build ops draft113 = store113 :=
  push store112 draft112 w113 page113 bank112 page113_checked
theorem bank114 : build ops draft114 = store114 :=
  push store113 draft113 w114 page114 bank113 page114_checked
theorem bank115 : build ops draft115 = store115 :=
  push store114 draft114 w115 page115 bank114 page115_checked
theorem bank116 : build ops draft116 = store116 :=
  push store115 draft115 w116 page116 bank115 page116_checked
theorem bank117 : build ops draft117 = store117 :=
  push store116 draft116 w117 page117 bank116 page117_checked
theorem bank118 : build ops draft118 = store118 :=
  push store117 draft117 w118 page118 bank117 page118_checked
theorem bank119 : build ops draft119 = store119 :=
  push store118 draft118 w119 page119 bank118 page119_checked
theorem bank120 : build ops draft120 = store120 :=
  push store119 draft119 w120 page120 bank119 page120_checked
theorem bank121 : build ops draft121 = store121 :=
  push store120 draft120 w121 page121 bank120 page121_checked
theorem bank122 : build ops draft122 = store122 :=
  push store121 draft121 w122 page122 bank121 page122_checked
theorem bank123 : build ops draft123 = store123 :=
  push store122 draft122 w123 page123 bank122 page123_checked
theorem bank124 : build ops draft124 = store124 :=
  push store123 draft123 w124 page124 bank123 page124_checked
theorem bank125 : build ops draft125 = store125 :=
  push store124 draft124 w125 page125 bank124 page125_checked
theorem bank126 : build ops draft126 = store126 :=
  push store125 draft125 w126 page126 bank125 page126_checked
theorem bank127 : build ops draft127 = store127 :=
  push store126 draft126 w127 page127 bank126 page127_checked
theorem bank128 : build ops draft128 = store128 :=
  push store127 draft127 w128 page128 bank127 page128_checked
theorem bank129 : build ops draft129 = store129 :=
  push store128 draft128 w129 page129 bank128 page129_checked
theorem bank130 : build ops draft130 = store130 :=
  push store129 draft129 w130 page130 bank129 page130_checked
theorem bank131 : build ops draft131 = store131 :=
  push store130 draft130 w131 page131 bank130 page131_checked
theorem bank132 : build ops draft132 = store132 :=
  push store131 draft131 w132 page132 bank131 page132_checked
theorem bank133 : build ops draft133 = store133 :=
  push store132 draft132 w133 page133 bank132 page133_checked
theorem bank134 : build ops draft134 = store134 :=
  push store133 draft133 w134 page134 bank133 page134_checked
theorem bank135 : build ops draft135 = store135 :=
  push store134 draft134 w135 page135 bank134 page135_checked
theorem bank136 : build ops draft136 = store136 :=
  push store135 draft135 w136 page136 bank135 page136_checked
theorem bank137 : build ops draft137 = store137 :=
  push store136 draft136 w137 page137 bank136 page137_checked
theorem bank138 : build ops draft138 = store138 :=
  push store137 draft137 w138 page138 bank137 page138_checked
theorem bank139 : build ops draft139 = store139 :=
  push store138 draft138 w139 page139 bank138 page139_checked
theorem bank140 : build ops draft140 = store140 :=
  push store139 draft139 w140 page140 bank139 page140_checked
theorem bank141 : build ops draft141 = store141 :=
  push store140 draft140 w141 page141 bank140 page141_checked
theorem bank142 : build ops draft142 = store142 :=
  push store141 draft141 w142 page142 bank141 page142_checked
theorem bank143 : build ops draft143 = store143 :=
  push store142 draft142 w143 page143 bank142 page143_checked
theorem bank144 : build ops draft144 = store144 :=
  push store143 draft143 w144 page144 bank143 page144_checked
theorem bank145 : build ops draft145 = store145 :=
  push store144 draft144 w145 page145 bank144 page145_checked
theorem bank146 : build ops draft146 = store146 :=
  push store145 draft145 w146 page146 bank145 page146_checked
theorem bank147 : build ops draft147 = store147 :=
  push store146 draft146 w147 page147 bank146 page147_checked
theorem bank148 : build ops draft148 = store148 :=
  push store147 draft147 w148 page148 bank147 page148_checked

theorem bankReady : build ops fullScript = store148 := by
  have e : fullScript = draft148 := by code_refl
  rw [e]
  exact bank148

end EMCProof.Sparse
