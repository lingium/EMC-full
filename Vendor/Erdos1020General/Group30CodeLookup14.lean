module

public import Vendor.Erdos1020General.Group29CodeLookup10

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/CodeLookup14.lean -/
section FileCodeLookup14
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red17994 : Term Key := (.add red17954 (.add red17958 (.add red17958 (.add red17962 (.add red17958 (.add red17962 (.add red17962 (.add red17966 (.add red17954 (.add red17958 (.add red17958 (.add red17962 (.add red17958 (.add red17962 (.add red17962 (.add red17966 (.add red17958 (.add red17962 (.add red17962 (.add red17966 (.add red17962 (.add red17966 (.add red17966 red17971)))))))))))))))))))))))
def red18017 : Term Key := (.add red17954 (.add red17954 (.add red17958 (.add red17954 (.add red17958 (.add red17958 (.add red17962 (.add red17954 (.add red17958 (.add red17958 (.add red17962 (.add red17958 (.add red17962 (.add red17962 (.add red17966 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17954 (.add red17958 (.add red17958 (.add red17962 red17994)))))))))))))))))))))))
def red18040 : Term Key := (.add red17958 (.add red17962 (.add red17958 (.add red17962 (.add red17962 (.add red17966 (.add red17946 (.add red17950 (.add red17950 (.add red17954 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17954 (.add red17958 (.add red17958 (.add red17962 (.add red17950 red18017)))))))))))))))))))))))
def red18063 : Term Key := (.add red17954 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17954 (.add red17958 (.add red17958 (.add red17962 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17954 (.add red17958 (.add red17958 (.add red17962 (.add red17954 (.add red17958 red18040)))))))))))))))))))))))
def red18086 : Term Key := (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17946 (.add red17950 (.add red17950 (.add red17954 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17954 (.add red17958 (.add red17958 (.add red17962 (.add red17946 (.add red17950 (.add red17950 red18063)))))))))))))))))))))))
def red18109 : Term Key := (.add red17958 (.add red17958 (.add red17962 (.add red17954 (.add red17958 (.add red17958 (.add red17962 (.add red17958 (.add red17962 (.add red17962 (.add red17966 (.add red17942 (.add red17946 (.add red17946 (.add red17950 (.add red17946 (.add red17950 (.add red17950 (.add red17954 (.add red17946 (.add red17950 (.add red17950 (.add red17954 red18086)))))))))))))))))))))))
def red18132 : Term Key := (.add red17958 (.add red17962 (.add red17946 (.add red17950 (.add red17950 (.add red17954 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17954 (.add red17958 (.add red17958 (.add red17962 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17954 red18109)))))))))))))))))))))))
def red18155 : Term Key := (.add red17954 (.add red17946 (.add red17950 (.add red17950 (.add red17954 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17946 (.add red17950 (.add red17950 (.add red17954 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17954 (.add red17958 red18132)))))))))))))))))))))))
def red18178 : Term Key := (.add red17946 (.add red17950 (.add red17950 (.add red17954 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17954 (.add red17958 (.add red17958 (.add red17962 (.add red17942 (.add red17946 (.add red17946 (.add red17950 (.add red17946 (.add red17950 (.add red17950 red18155)))))))))))))))))))))))
def red18201 : Term Key := (.add red17950 (.add red17950 (.add red17954 (.add red17950 (.add red17954 (.add red17954 (.add red17958 (.add red17942 (.add red17946 (.add red17946 (.add red17950 (.add red17946 (.add red17950 (.add red17950 (.add red17954 (.add red17946 (.add red17950 (.add red17950 (.add red17954 (.add red17950 (.add red17954 (.add red17954 (.add red17958 red18178)))))))))))))))))))))))
def red18224 : Term Key := (.add red17942 (.add red17946 (.add red17942 (.add red17946 (.add red17946 (.add red17950 (.add red17942 (.add red17946 (.add red17946 (.add red17950 (.add red17946 (.add red17950 (.add red17950 (.add red17954 (.add red17942 (.add red17946 (.add red17946 (.add red17950 (.add red17946 (.add red17950 (.add red17950 (.add red17954 (.add red17946 red18201)))))))))))))))))))))))
def red18227 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k163))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k163))) (.arg (.name .m)))) (.add red17942 red18224)))
def entry1045 : Entry := ⟨(.moment .v (.raw [1,1,1,1,1,1,1,1])),(.mul .one (.sub red9147 red18227)),fun _ _ => by code_refl⟩
def red18238 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k133))) (.mul .one (.atom Dict.k147))) (.arg (.name .m))))
def red18242 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k131))) (.mul .one (.atom Dict.k154))) (.arg (.name .m))))
def red18246 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k28))) (.mul .one (.atom Dict.k153))) (.arg (.name .m))))
def red18250 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one (.atom Dict.k25))) (.mul .one (.atom Dict.k152))) (.arg (.name .m))))
def red18254 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k18) red272) (.mul .one (.atom Dict.k22))) (.mul .one (.atom Dict.k151))) (.arg (.name .m))))
def red18258 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k19) red272) (.mul .one (.atom Dict.k3))) (.mul .one (.atom Dict.k150))) (.arg (.name .m))))
def red18263 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k148) red272) (.mul .one red2310)) (.mul .one (.atom Dict.k149))) (.arg (.name .m)))) .zero)
def red18286 : Term Key := (.add red18246 (.add red18250 (.add red18250 (.add red18254 (.add red18250 (.add red18254 (.add red18254 (.add red18258 (.add red18246 (.add red18250 (.add red18250 (.add red18254 (.add red18250 (.add red18254 (.add red18254 (.add red18258 (.add red18250 (.add red18254 (.add red18254 (.add red18258 (.add red18254 (.add red18258 (.add red18258 red18263)))))))))))))))))))))))
def red18309 : Term Key := (.add red18246 (.add red18246 (.add red18250 (.add red18246 (.add red18250 (.add red18250 (.add red18254 (.add red18246 (.add red18250 (.add red18250 (.add red18254 (.add red18250 (.add red18254 (.add red18254 (.add red18258 (.add red18242 (.add red18246 (.add red18246 (.add red18250 (.add red18246 (.add red18250 (.add red18250 (.add red18254 red18286)))))))))))))))))))))))
def red18332 : Term Key := (.add red18250 (.add red18254 (.add red18250 (.add red18254 (.add red18254 (.add red18258 (.add red18238 (.add red18242 (.add red18242 (.add red18246 (.add red18242 (.add red18246 (.add red18246 (.add red18250 (.add red18242 (.add red18246 (.add red18246 (.add red18250 (.add red18246 (.add red18250 (.add red18250 (.add red18254 (.add red18242 red18309)))))))))))))))))))))))
def red18355 : Term Key := (.add red18246 (.add red18242 (.add red18246 (.add red18246 (.add red18250 (.add red18242 (.add red18246 (.add red18246 (.add red18250 (.add red18246 (.add red18250 (.add red18250 (.add red18254 (.add red18242 (.add red18246 (.add red18246 (.add red18250 (.add red18246 (.add red18250 (.add red18250 (.add red18254 (.add red18246 (.add red18250 red18332)))))))))))))))))))))))
def red18378 : Term Key := (.add red18242 (.add red18246 (.add red18246 (.add red18250 (.add red18238 (.add red18242 (.add red18242 (.add red18246 (.add red18242 (.add red18246 (.add red18246 (.add red18250 (.add red18242 (.add red18246 (.add red18246 (.add red18250 (.add red18246 (.add red18250 (.add red18250 (.add red18254 (.add red18238 (.add red18242 (.add red18242 red18355)))))))))))))))))))))))
def red18391 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k147))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k147))) (.arg (.name .m)))) (.add red18238 (.add red18238 (.add red18242 (.add red18238 (.add red18242 (.add red18242 (.add red18246 (.add red18238 (.add red18242 (.add red18242 (.add red18246 red18378)))))))))))))
def entry1046 : Entry := ⟨(.moment .v (.raw [1,1,1,1,1,1,1])),(.mul .one (.sub red10094 red18391)),fun _ _ => by code_refl⟩
def red18402 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k154))) (.mul .one (.atom Dict.k171))) (.arg (.name .m))))
def red18406 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k137))) (.mul .one (.atom Dict.k176))) (.arg (.name .m))))
def red18410 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k132))) (.mul .one (.atom Dict.k175))) (.arg (.name .m))))
def red18414 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one (.atom Dict.k26))) (.mul .one (.atom Dict.k174))) (.arg (.name .m))))
def red18418 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k18) red272) (.mul .one (.atom Dict.k23))) (.mul .one (.atom Dict.k173))) (.arg (.name .m))))
def red18422 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k19) red272) (.mul .one (.atom Dict.k20))) (.mul .one (.atom Dict.k172))) (.arg (.name .m))))
def red18445 : Term Key := (.add red18410 (.add red17958 (.add red18414 (.add red17962 (.add red18414 (.add red17962 (.add red18418 (.add red17966 (.add red18410 (.add red17958 (.add red18414 (.add red17962 (.add red18414 (.add red17962 (.add red18418 (.add red17966 (.add red18414 (.add red17962 (.add red18418 (.add red17966 (.add red18418 (.add red17966 (.add red18422 red17971)))))))))))))))))))))))
def red18468 : Term Key := (.add red17954 (.add red18410 (.add red17958 (.add red18410 (.add red17958 (.add red18414 (.add red17962 (.add red18410 (.add red17958 (.add red18414 (.add red17962 (.add red18414 (.add red17962 (.add red18418 (.add red17966 (.add red18406 (.add red17954 (.add red18410 (.add red17958 (.add red18410 (.add red17958 (.add red18414 (.add red17962 red18445)))))))))))))))))))))))
def red18491 : Term Key := (.add red18414 (.add red17962 (.add red18414 (.add red17962 (.add red18418 (.add red17966 (.add red18402 (.add red17950 (.add red18406 (.add red17954 (.add red18406 (.add red17954 (.add red18410 (.add red17958 (.add red18406 (.add red17954 (.add red18410 (.add red17958 (.add red18410 (.add red17958 (.add red18414 (.add red17962 (.add red18406 red18468)))))))))))))))))))))))
def red18514 : Term Key := (.add red17954 (.add red18406 (.add red17954 (.add red18410 (.add red17958 (.add red18406 (.add red17954 (.add red18410 (.add red17958 (.add red18410 (.add red17958 (.add red18414 (.add red17962 (.add red18406 (.add red17954 (.add red18410 (.add red17958 (.add red18410 (.add red17958 (.add red18414 (.add red17962 (.add red18410 (.add red17958 red18491)))))))))))))))))))))))
def red18537 : Term Key := (.add red18406 (.add red17954 (.add red18410 (.add red17958 (.add red18402 (.add red17950 (.add red18406 (.add red17954 (.add red18406 (.add red17954 (.add red18410 (.add red17958 (.add red18406 (.add red17954 (.add red18410 (.add red17958 (.add red18410 (.add red17958 (.add red18414 (.add red17962 (.add red18402 (.add red17950 (.add red18406 red18514)))))))))))))))))))))))
def red18550 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k171))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k171))) (.arg (.name .m)))) (.add red17946 (.add red18402 (.add red17950 (.add red18402 (.add red17950 (.add red18406 (.add red17954 (.add red18402 (.add red17950 (.add red18406 (.add red17954 red18537)))))))))))))
def red18552 : Term Key := (.mul .one (.sub red10100 red18550))
def entry1047 : Entry := ⟨(.moment .v (.raw [1,1,1,1,1,1,2])),red18552,fun _ _ => by code_refl⟩
def red18561 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k131))) (.mul .one (.atom Dict.k133))) (.arg (.name .m))))
def red18565 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k28))) (.mul .one (.atom Dict.k137))) (.arg (.name .m))))
def red18569 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k25))) (.mul .one (.atom Dict.k136))) (.arg (.name .m))))
def red18573 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one (.atom Dict.k22))) (.mul .one (.atom Dict.k135))) (.arg (.name .m))))
def red18577 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k18) red272) (.mul .one (.atom Dict.k3))) (.mul .one (.atom Dict.k134))) (.arg (.name .m))))
def red18601 : Term Key := (.add red18573 (.add red18565 (.add red18569 (.add red18569 (.add red18573 (.add red18569 (.add red18573 (.add red18573 (.add red18577 (.add red18565 (.add red18569 (.add red18569 (.add red18573 (.add red18569 (.add red18573 (.add red18573 (.add red18577 (.add red18569 (.add red18573 (.add red18573 (.add red18577 (.add red18573 (.add red18577 (.add red18577 red2841))))))))))))))))))))))))
def red18624 : Term Key := (.add red18561 (.add red18565 (.add red18565 (.add red18569 (.add red18565 (.add red18569 (.add red18569 (.add red18573 (.add red18565 (.add red18569 (.add red18569 (.add red18573 (.add red18569 (.add red18573 (.add red18573 (.add red18577 (.add red18561 (.add red18565 (.add red18565 (.add red18569 (.add red18565 (.add red18569 (.add red18569 red18601)))))))))))))))))))))))
def red18640 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k133))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k133))) (.arg (.name .m)))) (.add red18561 (.add red18561 (.add red18565 (.add red18561 (.add red18565 (.add red18565 (.add red18569 (.add red18561 (.add red18565 (.add red18565 (.add red18569 (.add red18565 (.add red18569 (.add red18569 (.add red18573 red18624))))))))))))))))
def entry1048 : Entry := ⟨(.moment .v (.raw [1,1,1,1,1,1])),(.mul .one (.sub red10338 (.mul .one red18640))),fun _ _ => by code_refl⟩
def red18652 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k137))) (.mul .one (.atom Dict.k154))) (.arg (.name .m))))
def red18656 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k132))) (.mul .one (.atom Dict.k158))) (.arg (.name .m))))
def red18660 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k26))) (.mul .one (.atom Dict.k157))) (.arg (.name .m))))
def red18664 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one (.atom Dict.k23))) (.mul .one (.atom Dict.k156))) (.arg (.name .m))))
def red18668 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k18) red272) (.mul .one (.atom Dict.k20))) (.mul .one (.atom Dict.k155))) (.arg (.name .m))))
def red18691 : Term Key := (.add red18656 (.add red18250 (.add red18660 (.add red18254 (.add red18660 (.add red18254 (.add red18664 (.add red18258 (.add red18656 (.add red18250 (.add red18660 (.add red18254 (.add red18660 (.add red18254 (.add red18664 (.add red18258 (.add red18660 (.add red18254 (.add red18664 (.add red18258 (.add red18664 (.add red18258 (.add red18668 red18263)))))))))))))))))))))))
def red18714 : Term Key := (.add red18246 (.add red18656 (.add red18250 (.add red18656 (.add red18250 (.add red18660 (.add red18254 (.add red18656 (.add red18250 (.add red18660 (.add red18254 (.add red18660 (.add red18254 (.add red18664 (.add red18258 (.add red18652 (.add red18246 (.add red18656 (.add red18250 (.add red18656 (.add red18250 (.add red18660 (.add red18254 red18691)))))))))))))))))))))))
def red18731 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k154))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k154))) (.arg (.name .m)))) (.add red18242 (.add red18652 (.add red18246 (.add red18652 (.add red18246 (.add red18656 (.add red18250 (.add red18652 (.add red18246 (.add red18656 (.add red18250 (.add red18656 (.add red18250 (.add red18660 (.add red18254 (.add red18652 red18714)))))))))))))))))
def red18734 : Term Key := (.mul .one (.sub red10344 (.mul .one red18731)))
def entry1049 : Entry := ⟨(.moment .v (.raw [1,1,1,1,1,2])),red18734,fun _ _ => by code_refl⟩
def red18743 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k153))) (.mul .one (.atom Dict.k170))) (.arg (.name .m))))
def red18747 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k136))) (.mul .one (.atom Dict.k175))) (.arg (.name .m))))
def red18751 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k27))) (.mul .one (.atom Dict.k184))) (.arg (.name .m))))
def red18755 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one (.atom Dict.k24))) (.mul .one (.atom Dict.k183))) (.arg (.name .m))))
def red18759 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k18) red272) (.mul .one (.atom Dict.k21))) (.mul .one (.atom Dict.k182))) (.arg (.name .m))))
def red18782 : Term Key := (.add red18747 (.add red17958 (.add red18751 (.add red17962 (.add red18751 (.add red17962 (.add red18755 (.add red17966 (.add red18747 (.add red17958 (.add red18751 (.add red17962 (.add red18751 (.add red17962 (.add red18755 (.add red17966 (.add red18751 (.add red17962 (.add red18755 (.add red17966 (.add red18755 (.add red17966 (.add red18759 red17971)))))))))))))))))))))))
def red18805 : Term Key := (.add red17954 (.add red18747 (.add red17958 (.add red18747 (.add red17958 (.add red18751 (.add red17962 (.add red18747 (.add red17958 (.add red18751 (.add red17962 (.add red18751 (.add red17962 (.add red18755 (.add red17966 (.add red18743 (.add red17954 (.add red18747 (.add red17958 (.add red18747 (.add red17958 (.add red18751 (.add red17962 red18782)))))))))))))))))))))))
def red18822 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k170))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k170))) (.arg (.name .m)))) (.add red17950 (.add red18743 (.add red17954 (.add red18743 (.add red17954 (.add red18747 (.add red17958 (.add red18743 (.add red17954 (.add red18747 (.add red17958 (.add red18747 (.add red17958 (.add red18751 (.add red17962 (.add red18743 red18805)))))))))))))))))
def red18825 : Term Key := (.mul .one (.sub red10350 (.mul .one red18822)))
def entry1050 : Entry := ⟨(.moment .v (.raw [1,1,1,1,1,3])),red18825,fun _ _ => by code_refl⟩
def red18834 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k28))) (.mul .one (.atom Dict.k131))) (.arg (.name .m))))
def red18838 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k25))) (.mul .one (.atom Dict.k132))) (.arg (.name .m))))
def red18862 : Term Key := (.add red2445 (.add red18834 (.add red18838 (.add red18838 (.add red2445 (.add red18838 (.add red2445 (.add red2445 (.add red2453 (.add red18834 (.add red18838 (.add red18838 (.add red2445 (.add red18838 (.add red2445 (.add red2445 (.add red2453 (.add red18838 (.add red2445 (.add red2445 (.add red2453 (.add red2445 (.add red2453 (.add red2453 red2463))))))))))))))))))))))))
def red18870 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k131))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k131))) (.arg (.name .m)))) (.add red18834 (.add red18834 (.add red18838 (.add red18834 (.add red18838 (.add red18838 red18862))))))))
def entry1051 : Entry := ⟨(.moment .v (.raw [1,1,1,1,1])),(.mul .one (.sub red10421 red18870)),fun _ _ => by code_refl⟩
def red18881 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k158))) (.mul .one (.atom Dict.k176))) (.arg (.name .m))))
def red18885 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k141))) (.mul .one (.atom Dict.k179))) (.arg (.name .m))))
def red18889 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k138))) (.mul .one (.atom Dict.k178))) (.arg (.name .m))))
def red18893 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one (.atom Dict.k34))) (.mul .one (.atom Dict.k177))) (.arg (.name .m))))
def red18895 : Term Key := (.add red18893 (.add red18422 (.add red18422 red17971)))
def red18918 : Term Key := (.add red18414 (.add red18414 (.add red17962 (.add red18885 (.add red18414 (.add red18414 (.add red17962 (.add red18889 (.add red18418 (.add red18418 (.add red17966 (.add red18885 (.add red18414 (.add red18414 (.add red17962 (.add red18889 (.add red18418 (.add red18418 (.add red17966 (.add red18889 (.add red18418 (.add red18418 (.add red17966 red18895)))))))))))))))))))))))
def red18941 : Term Key := (.add red18414 (.add red17962 (.add red18881 (.add red18410 (.add red18410 (.add red17958 (.add red18885 (.add red18414 (.add red18414 (.add red17962 (.add red18885 (.add red18414 (.add red18414 (.add red17962 (.add red18889 (.add red18418 (.add red18418 (.add red17966 (.add red18881 (.add red18410 (.add red18410 (.add red17958 (.add red18885 red18918)))))))))))))))))))))))
def red18955 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k176))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k176))) (.arg (.name .m)))) (.add red18406 (.add red18406 (.add red17954 (.add red18881 (.add red18410 (.add red18410 (.add red17958 (.add red18881 (.add red18410 (.add red18410 (.add red17958 (.add red18885 (.add red18414 red18941))))))))))))))
def red18958 : Term Key := (.mul .one (.sub red10578 (.mul .one red18955)))
def entry1052 : Entry := ⟨(.moment .v (.raw [1,1,1,1,2,2])),red18958,fun _ _ => by code_refl⟩
def red18967 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k132))) (.mul .one (.atom Dict.k137))) (.arg (.name .m))))
def red18971 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k26))) (.mul .one (.atom Dict.k141))) (.arg (.name .m))))
def red18975 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k23))) (.mul .one (.atom Dict.k140))) (.arg (.name .m))))
def red18979 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one (.atom Dict.k20))) (.mul .one (.atom Dict.k139))) (.arg (.name .m))))
def red19003 : Term Key := (.add red18573 (.add red18967 (.add red18569 (.add red18971 (.add red18573 (.add red18971 (.add red18573 (.add red18975 (.add red18577 (.add red18967 (.add red18569 (.add red18971 (.add red18573 (.add red18971 (.add red18573 (.add red18975 (.add red18577 (.add red18971 (.add red18573 (.add red18975 (.add red18577 (.add red18975 (.add red18577 (.add red18979 red2841))))))))))))))))))))))))
def red19011 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k137))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k137))) (.arg (.name .m)))) (.add red18565 (.add red18967 (.add red18569 (.add red18967 (.add red18569 (.add red18971 red19003))))))))
def red19013 : Term Key := (.mul .one (.sub red10584 red19011))
def entry1053 : Entry := ⟨(.moment .v (.raw [1,1,1,1,2])),red19013,fun _ _ => by code_refl⟩
def red19022 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k136))) (.mul .one (.atom Dict.k153))) (.arg (.name .m))))
def red19026 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k27))) (.mul .one (.atom Dict.k157))) (.arg (.name .m))))
def red19030 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k24))) (.mul .one (.atom Dict.k160))) (.arg (.name .m))))
def red19034 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one (.atom Dict.k21))) (.mul .one (.atom Dict.k159))) (.arg (.name .m))))
def red19057 : Term Key := (.add red19022 (.add red18250 (.add red19026 (.add red18254 (.add red19026 (.add red18254 (.add red19030 (.add red18258 (.add red19022 (.add red18250 (.add red19026 (.add red18254 (.add red19026 (.add red18254 (.add red19030 (.add red18258 (.add red19026 (.add red18254 (.add red19030 (.add red18258 (.add red19030 (.add red18258 (.add red19034 red18263)))))))))))))))))))))))
def red19066 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k153))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k153))) (.arg (.name .m)))) (.add red18246 (.add red19022 (.add red18250 (.add red19022 (.add red18250 (.add red19026 (.add red18254 red19057)))))))))
def red19068 : Term Key := (.mul .one (.sub red10590 red19066))
def entry1054 : Entry := ⟨(.moment .v (.raw [1,1,1,1,3])),red19068,fun _ _ => by code_refl⟩
def red19077 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k152))) (.mul .one (.atom Dict.k169))) (.arg (.name .m))))
def red19081 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k135))) (.mul .one (.atom Dict.k174))) (.arg (.name .m))))
def red19085 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k44))) (.mul .one (.atom Dict.k183))) (.arg (.name .m))))
def red19089 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one (.atom Dict.k32))) (.mul .one (.atom Dict.k187))) (.arg (.name .m))))
def red19112 : Term Key := (.add red19077 (.add red17958 (.add red19081 (.add red17962 (.add red19081 (.add red17962 (.add red19085 (.add red17966 (.add red19077 (.add red17958 (.add red19081 (.add red17962 (.add red19081 (.add red17962 (.add red19085 (.add red17966 (.add red19081 (.add red17962 (.add red19085 (.add red17966 (.add red19085 (.add red17966 (.add red19089 red17971)))))))))))))))))))))))
def red19121 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k169))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k169))) (.arg (.name .m)))) (.add red17954 (.add red19077 (.add red17958 (.add red19077 (.add red17958 (.add red19081 (.add red17962 red19112)))))))))
def red19123 : Term Key := (.mul .one (.sub red10596 red19121))
def entry1055 : Entry := ⟨(.moment .v (.raw [1,1,1,1,4])),red19123,fun _ _ => by code_refl⟩
def entry1056 : Entry := ⟨(.moment .v (.raw [1,1,1,1])),(.mul .one (.sub red10600 (.mul .one red3000))),fun _ _ => by code_refl⟩
def red19135 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k141))) (.mul .one (.atom Dict.k158))) (.arg (.name .m))))
def red19139 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k138))) (.mul .one (.atom Dict.k181))) (.arg (.name .m))))
def red19143 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k34))) (.mul .one (.atom Dict.k180))) (.arg (.name .m))))
def red19145 : Term Key := (.add red19143 (.add red18668 (.add red18668 red18263)))
def red19168 : Term Key := (.add red18660 (.add red18660 (.add red18254 (.add red19135 (.add red18660 (.add red18660 (.add red18254 (.add red19139 (.add red18664 (.add red18664 (.add red18258 (.add red19135 (.add red18660 (.add red18660 (.add red18254 (.add red19139 (.add red18664 (.add red18664 (.add red18258 (.add red19139 (.add red18664 (.add red18664 (.add red18258 red19145)))))))))))))))))))))))
def red19174 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k158))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k158))) (.arg (.name .m)))) (.add red18656 (.add red18656 (.add red18250 (.add red19135 red19168))))))
def red19176 : Term Key := (.mul .one (.sub red10643 red19174))
def entry1057 : Entry := ⟨(.moment .v (.raw [1,1,1,2,2])),red19176,fun _ _ => by code_refl⟩
def red19185 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k26))) (.mul .one (.atom Dict.k132))) (.arg (.name .m))))
def red19189 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k23))) (.mul .one (.atom Dict.k138))) (.arg (.name .m))))
def red19204 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k132))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k132))) (.arg (.name .m)))) (.add red18838 (.add red19185 (.add red2445 (.add red19185 (.add red2445 (.add red19189 (.add red2453 (.add red19185 (.add red2445 (.add red19189 (.add red2453 (.add red19189 (.add red2453 (.add red2785 red2463)))))))))))))))
def red19207 : Term Key := (.mul .one (.sub red10649 (.mul .one red19204)))
def entry1058 : Entry := ⟨(.moment .v (.raw [1,1,1,2])),red19207,fun _ _ => by code_refl⟩
def red19216 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k27))) (.mul .one (.atom Dict.k136))) (.arg (.name .m))))
def red19220 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k24))) (.mul .one (.atom Dict.k140))) (.arg (.name .m))))
def red19234 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k136))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k136))) (.arg (.name .m)))) (.add red18569 (.add red19216 (.add red18573 (.add red19216 (.add red18573 (.add red19220 (.add red18577 (.add red19216 (.add red18573 (.add red19220 (.add red18577 (.add red19220 (.add red18577 (.add red2836 red2841)))))))))))))))
def red19237 : Term Key := (.mul .one (.sub red10655 (.mul .one red19234)))
def entry1059 : Entry := ⟨(.moment .v (.raw [1,1,1,3])),red19237,fun _ _ => by code_refl⟩
def red19246 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k135))) (.mul .one (.atom Dict.k152))) (.arg (.name .m))))
def red19250 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k44))) (.mul .one (.atom Dict.k156))) (.arg (.name .m))))
def red19255 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k32))) (.mul .one (.atom Dict.k159))) (.arg (.name .m)))) red18263)
def red19269 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k152))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k152))) (.arg (.name .m)))) (.add red18250 (.add red19246 (.add red18254 (.add red19246 (.add red18254 (.add red19250 (.add red18258 (.add red19246 (.add red18254 (.add red19250 (.add red18258 (.add red19250 (.add red18258 red19255))))))))))))))
def red19272 : Term Key := (.mul .one (.sub red10661 (.mul .one red19269)))
def entry1060 : Entry := ⟨(.moment .v (.raw [1,1,1,4])),red19272,fun _ _ => by code_refl⟩
def entry1061 : Entry := ⟨(.moment .v (.raw [1,1,1])),(.mul .one (.sub red2307 (.mul .one red2344))),fun _ _ => by code_refl⟩
def entry1062 : Entry := ⟨(.moment .v (.raw [1,1,2,1,1,1,1])),red18552,fun _ _ => by code_refl⟩
def entry1063 : Entry := ⟨(.moment .v (.raw [1,1,2,1,1,1])),red18734,fun _ _ => by code_refl⟩
def entry1064 : Entry := ⟨(.moment .v (.raw [1,1,2,1,1,2])),red18958,fun _ _ => by code_refl⟩
def entry1065 : Entry := ⟨(.moment .v (.raw [1,1,2,1,1])),red19013,fun _ _ => by code_refl⟩
def entry1066 : Entry := ⟨(.moment .v (.raw [1,1,2,1,2])),red19176,fun _ _ => by code_refl⟩
def red19283 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k157))) (.mul .one (.atom Dict.k175))) (.arg (.name .m))))
def red19287 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k140))) (.mul .one (.atom Dict.k178))) (.arg (.name .m))))
def red19291 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k36))) (.mul .one (.atom Dict.k185))) (.arg (.name .m))))
def red19293 : Term Key := (.add red19291 (.add red18422 (.add red18759 red17971)))
def red19316 : Term Key := (.add red18414 (.add red18751 (.add red17962 (.add red19283 (.add red18414 (.add red18751 (.add red17962 (.add red19287 (.add red18418 (.add red18755 (.add red17966 (.add red19283 (.add red18414 (.add red18751 (.add red17962 (.add red19287 (.add red18418 (.add red18755 (.add red17966 (.add red19287 (.add red18418 (.add red18755 (.add red17966 red19293)))))))))))))))))))))))
def red19322 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k175))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k175))) (.arg (.name .m)))) (.add red18410 (.add red18747 (.add red17958 (.add red19283 red19316))))))
def red19324 : Term Key := (.mul .one (.sub red10707 red19322))
def entry1067 : Entry := ⟨(.moment .v (.raw [1,1,2,1,3])),red19324,fun _ _ => by code_refl⟩
def entry1068 : Entry := ⟨(.moment .v (.raw [1,1,2,1])),red19207,fun _ _ => by code_refl⟩
def red19333 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k181))) (.mul .one (.atom Dict.k179))) (.arg (.name .m))))
def red19337 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k142))) (.mul .one (.atom Dict.k186))) (.arg (.name .m))))
def red19341 : Term Key := (.add red19337 (.add red18893 (.add red18893 (.add red18422 red18895))))
def red19364 : Term Key := (.add red18885 (.add red18885 (.add red18414 (.add red18885 (.add red18414 (.add red18414 (.add red17962 (.add red19333 (.add red18889 (.add red18889 (.add red18418 (.add red18889 (.add red18418 (.add red18418 (.add red17966 (.add red19333 (.add red18889 (.add red18889 (.add red18418 (.add red18889 (.add red18418 (.add red18418 (.add red17966 red19341)))))))))))))))))))))))
def red19366 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k179))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k179))) (.arg (.name .m)))) red19364))
def red19368 : Term Key := (.mul .one (.sub red10760 red19366))
def entry1069 : Entry := ⟨(.moment .v (.raw [1,1,2,2,2])),red19368,fun _ _ => by code_refl⟩
def red19377 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k138))) (.mul .one (.atom Dict.k141))) (.arg (.name .m))))
def red19381 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k34))) (.mul .one (.atom Dict.k142))) (.arg (.name .m))))
def red19383 : Term Key := (.add red19381 (.add red18979 (.add red18979 red2841)))
def red19396 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k141))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k141))) (.arg (.name .m)))) (.add red18971 (.add red18971 (.add red18573 (.add red19377 (.add red18975 (.add red18975 (.add red18577 (.add red19377 (.add red18975 (.add red18975 (.add red18577 red19383)))))))))))))
def red19398 : Term Key := (.mul .one (.sub red10776 red19396))
def entry1070 : Entry := ⟨(.moment .v (.raw [1,1,2,2])),red19398,fun _ _ => by code_refl⟩
def red19407 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k140))) (.mul .one (.atom Dict.k157))) (.arg (.name .m))))
def red19411 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k36))) (.mul .one (.atom Dict.k180))) (.arg (.name .m))))
def red19413 : Term Key := (.add red19411 (.add red18668 (.add red19034 red18263)))
def red19426 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k157))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k157))) (.arg (.name .m)))) (.add red18660 (.add red19026 (.add red18254 (.add red19407 (.add red18664 (.add red19030 (.add red18258 (.add red19407 (.add red18664 (.add red19030 (.add red18258 red19413)))))))))))))
def red19428 : Term Key := (.mul .one (.sub red10792 red19426))
def entry1071 : Entry := ⟨(.moment .v (.raw [1,1,2,3])),red19428,fun _ _ => by code_refl⟩
def red19437 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k156))) (.mul .one (.atom Dict.k174))) (.arg (.name .m))))
def red19441 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k139))) (.mul .one (.atom Dict.k177))) (.arg (.name .m))))
def red19443 : Term Key := (.add red19441 (.add red18422 (.add red19089 red17971)))
def red19456 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k174))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k174))) (.arg (.name .m)))) (.add red18414 (.add red19081 (.add red17962 (.add red19437 (.add red18418 (.add red19085 (.add red17966 (.add red19437 (.add red18418 (.add red19085 (.add red17966 red19443)))))))))))))
def red19458 : Term Key := (.mul .one (.sub red10798 red19456))
def entry1072 : Entry := ⟨(.moment .v (.raw [1,1,2,4])),red19458,fun _ _ => by code_refl⟩
def red19460 : Term Key := (.mul .one (.sub red2379 (.mul .one red2418)))
def entry1073 : Entry := ⟨(.moment .v (.raw [1,1,2])),red19460,fun _ _ => by code_refl⟩
def red19462 : Term Key := (.mul .one (.sub red2429 red2471))
def entry1074 : Entry := ⟨(.moment .v (.raw [1,1,3])),red19462,fun _ _ => by code_refl⟩
def red19471 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k44))) (.mul .one (.atom Dict.k135))) (.arg (.name .m))))
def red19476 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k32))) (.mul .one (.atom Dict.k139))) (.arg (.name .m)))) red2841)
def red19483 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k135))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k135))) (.arg (.name .m)))) (.add red18573 (.add red19471 (.add red18577 (.add red19471 (.add red18577 red19476)))))))
def red19485 : Term Key := (.mul .one (.sub red10810 red19483))
def entry1075 : Entry := ⟨(.moment .v (.raw [1,1,4])),red19485,fun _ _ => by code_refl⟩
def entry1076 : Entry := ⟨(.moment .v (.raw [1,1])),(.mul .one (.sub red2353 (.mul .one red2370))),fun _ _ => by code_refl⟩
def entry1077 : Entry := ⟨(.moment .v (.raw [1,2,1,1,1,1])),red18734,fun _ _ => by code_refl⟩
def entry1078 : Entry := ⟨(.moment .v (.raw [1,2,1,1,1])),red19013,fun _ _ => by code_refl⟩
def entry1079 : Entry := ⟨(.moment .v (.raw [1,2,1,1,2])),red19176,fun _ _ => by code_refl⟩
def entry1080 : Entry := ⟨(.moment .v (.raw [1,2,1,1])),red19207,fun _ _ => by code_refl⟩
def entry1081 : Entry := ⟨(.moment .v (.raw [1,2,1,2])),red19398,fun _ _ => by code_refl⟩
def entry1082 : Entry := ⟨(.moment .v (.raw [1,2,1,3])),red19428,fun _ _ => by code_refl⟩
def entry1083 : Entry := ⟨(.moment .v (.raw [1,2,1])),red19460,fun _ _ => by code_refl⟩
def red19508 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k181))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k181))) (.arg (.name .m)))) (.add red19139 (.add red19139 (.add red18664 (.add red19139 (.add red18664 (.add red18664 (.add red18258 (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k142))) (.mul .one (.atom Dict.k181))) (.arg (.name .m)))) (.add red19143 (.add red19143 (.add red18668 red19145))))))))))))
def red19511 : Term Key := (.mul .one (.sub red10831 (.mul .one red19508)))
def entry1084 : Entry := ⟨(.moment .v (.raw [1,2,2,2])),red19511,fun _ _ => by code_refl⟩
def red19526 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k138))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k138))) (.arg (.name .m)))) (.add red19189 (.add red19189 (.add red2453 (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k34))) (.mul .one (.atom Dict.k138))) (.arg (.name .m)))) (.add red2785 (.add red2785 red2463)))))))
def red19529 : Term Key := (.mul .one (.sub red10840 (.mul .one red19526)))
def entry1085 : Entry := ⟨(.moment .v (.raw [1,2,2])),red19529,fun _ _ => by code_refl⟩
def red19544 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k140))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k140))) (.arg (.name .m)))) (.add red18975 (.add red19220 (.add red18577 (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k36))) (.mul .one (.atom Dict.k140))) (.arg (.name .m)))) (.add red18979 (.add red2836 red2841)))))))
def red19547 : Term Key := (.mul .one (.sub red10849 (.mul .one red19544)))
def entry1086 : Entry := ⟨(.moment .v (.raw [1,2,3])),red19547,fun _ _ => by code_refl⟩
def red19562 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k156))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k156))) (.arg (.name .m)))) (.add red18664 (.add red19250 (.add red18258 (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k139))) (.mul .one (.atom Dict.k156))) (.arg (.name .m)))) (.add red18668 red19255))))))
def red19565 : Term Key := (.mul .one (.sub red10855 (.mul .one red19562)))
def entry1087 : Entry := ⟨(.moment .v (.raw [1,2,4])),red19565,fun _ _ => by code_refl⟩
def red19567 : Term Key := (.mul .one (.sub red2694 (.mul .one red2706)))
def entry1088 : Entry := ⟨(.moment .v (.raw [1,2])),red19567,fun _ _ => by code_refl⟩
def entry1089 : Entry := ⟨(.moment .v (.raw [1,3,1,1,1,1])),red18825,fun _ _ => by code_refl⟩
def entry1090 : Entry := ⟨(.moment .v (.raw [1,3,1,1,1])),red19068,fun _ _ => by code_refl⟩
def entry1091 : Entry := ⟨(.moment .v (.raw [1,3,1,1,2])),red19324,fun _ _ => by code_refl⟩
def entry1092 : Entry := ⟨(.moment .v (.raw [1,3,1,1])),red19237,fun _ _ => by code_refl⟩
def entry1093 : Entry := ⟨(.moment .v (.raw [1,3,1,2])),red19428,fun _ _ => by code_refl⟩
def red19576 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k160))) (.mul .one (.atom Dict.k184))) (.arg (.name .m))))
def red19593 : Term Key := (.add red18751 (.add red18751 (.add red17962 (.add red19576 (.add red18755 (.add red18755 (.add red17966 (.add red19576 (.add red18755 (.add red18755 (.add red17966 (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k39))) (.mul .one (.atom Dict.k185))) (.arg (.name .m)))) (.add red18759 (.add red18759 red17971))))))))))))))
def red19595 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k184))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k184))) (.arg (.name .m)))) red19593))
def entry1094 : Entry := ⟨(.moment .v (.raw [1,3,1,3])),(.mul .one (.sub red10873 red19595)),fun _ _ => by code_refl⟩
def entry1095 : Entry := ⟨(.moment .v (.raw [1,3,1])),red19462,fun _ _ => by code_refl⟩
def red19618 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k178))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k178))) (.arg (.name .m)))) (.add red18889 (.add red19287 (.add red18418 (.add red19287 (.add red18418 (.add red18755 (.add red17966 (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k180))) (.mul .one (.atom Dict.k178))) (.arg (.name .m)))) (.add red18893 (.add red19291 (.add red18422 red19293))))))))))))
def red19621 : Term Key := (.mul .one (.sub red10892 (.mul .one red19618)))
def entry1096 : Entry := ⟨(.moment .v (.raw [1,3,2,2])),red19621,fun _ _ => by code_refl⟩
def entry1097 : Entry := ⟨(.moment .v (.raw [1,3,2])),red19547,fun _ _ => by code_refl⟩
def red19636 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k160))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k160))) (.arg (.name .m)))) (.add red19030 (.add red19030 (.add red18258 (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k39))) (.mul .one (.atom Dict.k160))) (.arg (.name .m)))) (.add red19034 (.add red19034 red18263)))))))
def red19639 : Term Key := (.mul .one (.sub red10901 (.mul .one red19636)))
def entry1098 : Entry := ⟨(.moment .v (.raw [1,3,3])),red19639,fun _ _ => by code_refl⟩
def red19654 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k183))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k183))) (.arg (.name .m)))) (.add red18755 (.add red19085 (.add red17966 (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k159))) (.mul .one (.atom Dict.k183))) (.arg (.name .m)))) (.add red18759 (.add red19089 red17971)))))))
def red19657 : Term Key := (.mul .one (.sub red10910 (.mul .one red19654)))
def entry1099 : Entry := ⟨(.moment .v (.raw [1,3,4])),red19657,fun _ _ => by code_refl⟩

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup14

/- Erdos1020General/CodeLookup15.lean -/
section FileCodeLookup15
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red19659 : Term Key := (.mul .one (.sub red2715 (.mul .one red2727)))
def entry1100 : Entry := ⟨(.moment .v (.raw [1,3])),red19659,fun _ _ => by code_refl⟩
def red19672 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k44))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k44))) (.arg (.name .m)))) (.add red2453 (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k32))) (.mul .one (.atom Dict.k44))) (.arg (.name .m)))) red2463))))
def red19674 : Term Key := (.mul .one (.sub red10918 red19672))
def entry1101 : Entry := ⟨(.moment .v (.raw [1,4])),red19674,fun _ _ => by code_refl⟩
def entry1102 : Entry := ⟨(.moment .v (.raw [1])),(.mul .one (.sub (.mul .one red2538) (.mul .one red2527))),fun _ _ => by code_refl⟩
def entry1103 : Entry := ⟨(.moment .v (.raw [2,1,1,1,1])),red19013,fun _ _ => by code_refl⟩
def entry1104 : Entry := ⟨(.moment .v (.raw [2,1,1,1])),red19207,fun _ _ => by code_refl⟩
def entry1105 : Entry := ⟨(.moment .v (.raw [2,1,1,2])),red19398,fun _ _ => by code_refl⟩
def entry1106 : Entry := ⟨(.moment .v (.raw [2,1,1])),red19460,fun _ _ => by code_refl⟩
def entry1107 : Entry := ⟨(.moment .v (.raw [2,1,2])),red19529,fun _ _ => by code_refl⟩
def entry1108 : Entry := ⟨(.moment .v (.raw [2,1,3])),red19547,fun _ _ => by code_refl⟩
def entry1109 : Entry := ⟨(.moment .v (.raw [2,1])),red19567,fun _ _ => by code_refl⟩
def entry1110 : Entry := ⟨(.moment .v (.raw [2,2,1,1,1,1])),red18958,fun _ _ => by code_refl⟩
def entry1111 : Entry := ⟨(.moment .v (.raw [2,2,1,1,1])),red19176,fun _ _ => by code_refl⟩
def entry1112 : Entry := ⟨(.moment .v (.raw [2,2,1,1,2])),red19368,fun _ _ => by code_refl⟩
def entry1113 : Entry := ⟨(.moment .v (.raw [2,2,1,1])),red19398,fun _ _ => by code_refl⟩
def entry1114 : Entry := ⟨(.moment .v (.raw [2,2,1,2])),red19511,fun _ _ => by code_refl⟩
def entry1115 : Entry := ⟨(.moment .v (.raw [2,2,1,3])),red19621,fun _ _ => by code_refl⟩
def entry1116 : Entry := ⟨(.moment .v (.raw [2,2,1])),red19529,fun _ _ => by code_refl⟩
def red19690 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k186))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k186))) (.arg (.name .m)))) (.add red19337 (.add red19337 (.add red18893 (.add red19337 (.add red18893 (.add red18893 (.add red18422 red19341)))))))))
def entry1117 : Entry := ⟨(.moment .v (.raw [2,2,2,2])),(.mul .one (.sub red10940 red19690)),fun _ _ => by code_refl⟩
def red19702 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k142))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k142))) (.arg (.name .m)))) (.add red19381 (.add red19381 (.add red18979 red19383)))))
def entry1118 : Entry := ⟨(.moment .v (.raw [2,2,2])),(.mul .one (.sub red10950 red19702)),fun _ _ => by code_refl⟩
def red19714 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k180))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k180))) (.arg (.name .m)))) (.add red19143 (.add red19411 (.add red18668 red19413)))))
def red19716 : Term Key := (.mul .one (.sub red10960 red19714))
def entry1119 : Entry := ⟨(.moment .v (.raw [2,2,3])),red19716,fun _ _ => by code_refl⟩
def red19726 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k177))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k177))) (.arg (.name .m)))) (.add red18893 (.add red19441 (.add red18422 red19443)))))
def red19728 : Term Key := (.mul .one (.sub red10966 red19726))
def entry1120 : Entry := ⟨(.moment .v (.raw [2,2,4])),red19728,fun _ _ => by code_refl⟩
def entry1121 : Entry := ⟨(.moment .v (.raw [2,2])),(.mul .one (.sub red2760 (.mul .one red2767))),fun _ _ => by code_refl⟩
def red19732 : Term Key := (.mul .one (.sub red2776 red2788))
def entry1122 : Entry := ⟨(.moment .v (.raw [2,3])),red19732,fun _ _ => by code_refl⟩
def red19740 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k139))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k139))) (.arg (.name .m)))) (.add red18979 red19476)))
def red19742 : Term Key := (.mul .one (.sub red10976 red19740))
def entry1123 : Entry := ⟨(.moment .v (.raw [2,4])),red19742,fun _ _ => by code_refl⟩
def entry1124 : Entry := ⟨(.moment .v (.raw [2])),(.mul .one (.sub (.mul .one red2750) (.mul .one red2744))),fun _ _ => by code_refl⟩
def entry1125 : Entry := ⟨(.moment .v (.raw [3,1,1,1,1])),red19068,fun _ _ => by code_refl⟩
def entry1126 : Entry := ⟨(.moment .v (.raw [3,1,1,1])),red19237,fun _ _ => by code_refl⟩
def entry1127 : Entry := ⟨(.moment .v (.raw [3,1,1,2])),red19428,fun _ _ => by code_refl⟩
def entry1128 : Entry := ⟨(.moment .v (.raw [3,1,1])),red19462,fun _ _ => by code_refl⟩
def entry1129 : Entry := ⟨(.moment .v (.raw [3,1,2])),red19547,fun _ _ => by code_refl⟩
def entry1130 : Entry := ⟨(.moment .v (.raw [3,1,3])),red19639,fun _ _ => by code_refl⟩
def entry1131 : Entry := ⟨(.moment .v (.raw [3,1])),red19659,fun _ _ => by code_refl⟩
def entry1132 : Entry := ⟨(.moment .v (.raw [3,2,2])),red19716,fun _ _ => by code_refl⟩
def entry1133 : Entry := ⟨(.moment .v (.raw [3,2])),red19732,fun _ _ => by code_refl⟩
def entry1134 : Entry := ⟨(.moment .v (.raw [3,3])),(.mul .one (.sub red2823 red2845)),fun _ _ => by code_refl⟩
def red19754 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k159))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k159))) (.arg (.name .m)))) (.add red19034 red19255)))
def red19756 : Term Key := (.mul .one (.sub red10987 red19754))
def entry1135 : Entry := ⟨(.moment .v (.raw [3,4])),red19756,fun _ _ => by code_refl⟩
def entry1136 : Entry := ⟨(.moment .v (.raw [3])),(.mul .one (.sub (.mul .one red2811) (.mul .one red2805))),fun _ _ => by code_refl⟩
def entry1137 : Entry := ⟨(.moment .v (.raw [4,1,1,1,1])),red19123,fun _ _ => by code_refl⟩
def entry1138 : Entry := ⟨(.moment .v (.raw [4,1,1,1])),red19272,fun _ _ => by code_refl⟩
def entry1139 : Entry := ⟨(.moment .v (.raw [4,1,1,2])),red19458,fun _ _ => by code_refl⟩
def entry1140 : Entry := ⟨(.moment .v (.raw [4,1,1])),red19485,fun _ _ => by code_refl⟩
def entry1141 : Entry := ⟨(.moment .v (.raw [4,1,2])),red19565,fun _ _ => by code_refl⟩
def entry1142 : Entry := ⟨(.moment .v (.raw [4,1,3])),red19657,fun _ _ => by code_refl⟩
def entry1143 : Entry := ⟨(.moment .v (.raw [4,1])),red19674,fun _ _ => by code_refl⟩
def entry1144 : Entry := ⟨(.moment .v (.raw [4,2,2])),red19728,fun _ _ => by code_refl⟩
def entry1145 : Entry := ⟨(.moment .v (.raw [4,2])),red19742,fun _ _ => by code_refl⟩
def entry1146 : Entry := ⟨(.moment .v (.raw [4,3])),red19756,fun _ _ => by code_refl⟩
def red19766 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k187))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k187))) (.arg (.name .m)))) (.add red19089 (.add red19089 red17971))))
def entry1147 : Entry := ⟨(.moment .v (.raw [4,4])),(.mul .one (.sub red10996 red19766)),fun _ _ => by code_refl⟩
def entry1148 : Entry := ⟨(.moment .v (.raw [4])),(.mul .one (.sub (.mul .one red3422) (.mul .one red2863))),fun _ _ => by code_refl⟩
def entry1149 : Entry := ⟨(.moment .v (.raw [])),(.mul .one (.sub (.mul .one red2546) (.mul .one red2553))),fun _ _ => by code_refl⟩
def entry1150 : Entry := ⟨Dict.k8,(.mul .one red11434),fun _ _ => by code_refl⟩
def entry1151 : Entry := ⟨Dict.k11,(.mul .one red11440),fun _ _ => by code_refl⟩
def entry1152 : Entry := ⟨(.moment .v (.square .U .J)),(.mul .one red11440),fun _ _ => by code_refl⟩
def entry1153 : Entry := ⟨Dict.k14,(.mul .one red11446),fun _ _ => by code_refl⟩
def entry1154 : Entry := ⟨Dict.k162,(.mul .one red17831),fun _ _ => by code_refl⟩
def entry1155 : Entry := ⟨Dict.k145,(.mul .one red17836),fun _ _ => by code_refl⟩
def entry1156 : Entry := ⟨Dict.k192,(.mul .one red17841),fun _ _ => by code_refl⟩
def entry1157 : Entry := ⟨Dict.k123,(.mul .one red17846),fun _ _ => by code_refl⟩
def entry1158 : Entry := ⟨Dict.k146,(.mul .one red17851),fun _ _ => by code_refl⟩
def entry1159 : Entry := ⟨Dict.k193,(.mul .one red17856),fun _ _ => by code_refl⟩
def entry1160 : Entry := ⟨Dict.k91,(.mul .one red17805),fun _ _ => by code_refl⟩
def entry1161 : Entry := ⟨(.moment .w (.field .J [2,1,1])),(.mul .one red17841),fun _ _ => by code_refl⟩
def entry1162 : Entry := ⟨(.moment .w (.field .J [2,1])),(.mul .one red17851),fun _ _ => by code_refl⟩
def entry1163 : Entry := ⟨Dict.k194,(.mul .one red17863),fun _ _ => by code_refl⟩
def entry1164 : Entry := ⟨Dict.k98,(.mul .one red17812),fun _ _ => by code_refl⟩
def entry1165 : Entry := ⟨Dict.k106,(.mul .one red17819),fun _ _ => by code_refl⟩
def entry1166 : Entry := ⟨Dict.k195,(.mul .one red17872),fun _ _ => by code_refl⟩
def entry1167 : Entry := ⟨Dict.k6,(.mul .one red11134),fun _ _ => by code_refl⟩
def entry1168 : Entry := ⟨Dict.k161,(.mul .one red17879),fun _ _ => by code_refl⟩
def entry1169 : Entry := ⟨Dict.k143,(.mul .one red17884),fun _ _ => by code_refl⟩
def entry1170 : Entry := ⟨Dict.k188,(.mul .one red17889),fun _ _ => by code_refl⟩
def entry1171 : Entry := ⟨Dict.k121,(.mul .one red17894),fun _ _ => by code_refl⟩
def entry1172 : Entry := ⟨Dict.k144,(.mul .one red17899),fun _ _ => by code_refl⟩
def entry1173 : Entry := ⟨Dict.k189,(.mul .one red17904),fun _ _ => by code_refl⟩
def entry1174 : Entry := ⟨Dict.k89,(.mul .one red17909),fun _ _ => by code_refl⟩
def entry1175 : Entry := ⟨(.moment .w (.field .U [2,1,1])),(.mul .one red17889),fun _ _ => by code_refl⟩
def entry1176 : Entry := ⟨(.moment .w (.field .U [2,1])),(.mul .one red17899),fun _ _ => by code_refl⟩
def entry1177 : Entry := ⟨Dict.k190,(.mul .one red17914),fun _ _ => by code_refl⟩
def entry1178 : Entry := ⟨Dict.k96,(.mul .one red17919),fun _ _ => by code_refl⟩
def entry1179 : Entry := ⟨Dict.k104,(.mul .one red17924),fun _ _ => by code_refl⟩
def entry1180 : Entry := ⟨Dict.k191,(.mul .one red17929),fun _ _ => by code_refl⟩
def entry1181 : Entry := ⟨Dict.k5,(.mul .one red11180),fun _ _ => by code_refl⟩
def entry1182 : Entry := ⟨(.moment .w (.raw [1,1,1,1,1,1,1,1])),(.mul .one red18227),fun _ _ => by code_refl⟩
def entry1183 : Entry := ⟨(.moment .w (.raw [1,1,1,1,1,1,1])),(.mul .one red18391),fun _ _ => by code_refl⟩
def entry1184 : Entry := ⟨(.moment .w (.raw [1,1,1,1,1,1,2])),(.mul .one red18550),fun _ _ => by code_refl⟩
def entry1185 : Entry := ⟨(.moment .w (.raw [1,1,1,1,1,1])),(.mul .one (.mul .one red18640)),fun _ _ => by code_refl⟩
def entry1186 : Entry := ⟨(.moment .w (.raw [1,1,1,1,1,2])),(.mul .one (.mul .one red18731)),fun _ _ => by code_refl⟩
def entry1187 : Entry := ⟨(.moment .w (.raw [1,1,1,1,1,3])),(.mul .one (.mul .one red18822)),fun _ _ => by code_refl⟩
def entry1188 : Entry := ⟨(.moment .w (.raw [1,1,1,1,1])),(.mul .one red18870),fun _ _ => by code_refl⟩
def entry1189 : Entry := ⟨(.moment .w (.raw [1,1,1,1,2,2])),(.mul .one (.mul .one red18955)),fun _ _ => by code_refl⟩
def entry1190 : Entry := ⟨(.moment .w (.raw [1,1,1,1,2])),(.mul .one red19011),fun _ _ => by code_refl⟩
def entry1191 : Entry := ⟨(.moment .w (.raw [1,1,1,1,3])),(.mul .one red19066),fun _ _ => by code_refl⟩
def entry1192 : Entry := ⟨(.moment .w (.raw [1,1,1,1,4])),(.mul .one red19121),fun _ _ => by code_refl⟩
def entry1193 : Entry := ⟨(.moment .w (.raw [1,1,1,1])),(.mul .one (.mul .one red3000)),fun _ _ => by code_refl⟩
def entry1194 : Entry := ⟨(.moment .w (.raw [1,1,1,2,2])),(.mul .one red19174),fun _ _ => by code_refl⟩
def entry1195 : Entry := ⟨(.moment .w (.raw [1,1,1,2])),(.mul .one (.mul .one red19204)),fun _ _ => by code_refl⟩
def entry1196 : Entry := ⟨(.moment .w (.raw [1,1,1,3])),(.mul .one (.mul .one red19234)),fun _ _ => by code_refl⟩
def entry1197 : Entry := ⟨(.moment .w (.raw [1,1,1,4])),(.mul .one (.mul .one red19269)),fun _ _ => by code_refl⟩
def entry1198 : Entry := ⟨(.moment .w (.raw [1,1,1])),(.mul .one (.mul .one red2344)),fun _ _ => by code_refl⟩
def entry1199 : Entry := ⟨(.moment .w (.raw [1,1,2,1,1,1,1])),(.mul .one red18550),fun _ _ => by code_refl⟩
def entry1200 : Entry := ⟨(.moment .w (.raw [1,1,2,1,1,1])),(.mul .one (.mul .one red18731)),fun _ _ => by code_refl⟩
def entry1201 : Entry := ⟨(.moment .w (.raw [1,1,2,1,1,2])),(.mul .one (.mul .one red18955)),fun _ _ => by code_refl⟩
def entry1202 : Entry := ⟨(.moment .w (.raw [1,1,2,1,1])),(.mul .one red19011),fun _ _ => by code_refl⟩
def entry1203 : Entry := ⟨(.moment .w (.raw [1,1,2,1,2])),(.mul .one red19174),fun _ _ => by code_refl⟩
def entry1204 : Entry := ⟨(.moment .w (.raw [1,1,2,1,3])),(.mul .one red19322),fun _ _ => by code_refl⟩
def entry1205 : Entry := ⟨(.moment .w (.raw [1,1,2,1])),(.mul .one (.mul .one red19204)),fun _ _ => by code_refl⟩
def entry1206 : Entry := ⟨(.moment .w (.raw [1,1,2,2,2])),(.mul .one red19366),fun _ _ => by code_refl⟩
def entry1207 : Entry := ⟨(.moment .w (.raw [1,1,2,2])),(.mul .one red19396),fun _ _ => by code_refl⟩
def entry1208 : Entry := ⟨(.moment .w (.raw [1,1,2,3])),(.mul .one red19426),fun _ _ => by code_refl⟩
def entry1209 : Entry := ⟨(.moment .w (.raw [1,1,2,4])),(.mul .one red19456),fun _ _ => by code_refl⟩
def entry1210 : Entry := ⟨(.moment .w (.raw [1,1,2])),(.mul .one (.mul .one red2418)),fun _ _ => by code_refl⟩
def entry1211 : Entry := ⟨(.moment .w (.raw [1,1,3])),(.mul .one red2471),fun _ _ => by code_refl⟩
def entry1212 : Entry := ⟨(.moment .w (.raw [1,1,4])),(.mul .one red19483),fun _ _ => by code_refl⟩
def entry1213 : Entry := ⟨(.moment .w (.raw [1,1])),(.mul .one (.mul .one red2370)),fun _ _ => by code_refl⟩
def entry1214 : Entry := ⟨(.moment .w (.raw [1,2,1,1,1,1])),(.mul .one (.mul .one red18731)),fun _ _ => by code_refl⟩
def entry1215 : Entry := ⟨(.moment .w (.raw [1,2,1,1,1])),(.mul .one red19011),fun _ _ => by code_refl⟩
def entry1216 : Entry := ⟨(.moment .w (.raw [1,2,1,1,2])),(.mul .one red19174),fun _ _ => by code_refl⟩
def entry1217 : Entry := ⟨(.moment .w (.raw [1,2,1,1])),(.mul .one (.mul .one red19204)),fun _ _ => by code_refl⟩
def entry1218 : Entry := ⟨(.moment .w (.raw [1,2,1,2])),(.mul .one red19396),fun _ _ => by code_refl⟩
def entry1219 : Entry := ⟨(.moment .w (.raw [1,2,1,3])),(.mul .one red19426),fun _ _ => by code_refl⟩
def entry1220 : Entry := ⟨(.moment .w (.raw [1,2,1])),(.mul .one (.mul .one red2418)),fun _ _ => by code_refl⟩
def entry1221 : Entry := ⟨(.moment .w (.raw [1,2,2,2])),(.mul .one (.mul .one red19508)),fun _ _ => by code_refl⟩
def entry1222 : Entry := ⟨(.moment .w (.raw [1,2,2])),(.mul .one (.mul .one red19526)),fun _ _ => by code_refl⟩
def entry1223 : Entry := ⟨(.moment .w (.raw [1,2,3])),(.mul .one (.mul .one red19544)),fun _ _ => by code_refl⟩
def entry1224 : Entry := ⟨(.moment .w (.raw [1,2,4])),(.mul .one (.mul .one red19562)),fun _ _ => by code_refl⟩
def entry1225 : Entry := ⟨(.moment .w (.raw [1,2])),(.mul .one (.mul .one red2706)),fun _ _ => by code_refl⟩
def entry1226 : Entry := ⟨(.moment .w (.raw [1,3,1,1,1,1])),(.mul .one (.mul .one red18822)),fun _ _ => by code_refl⟩
def entry1227 : Entry := ⟨(.moment .w (.raw [1,3,1,1,1])),(.mul .one red19066),fun _ _ => by code_refl⟩
def entry1228 : Entry := ⟨(.moment .w (.raw [1,3,1,1,2])),(.mul .one red19322),fun _ _ => by code_refl⟩
def entry1229 : Entry := ⟨(.moment .w (.raw [1,3,1,1])),(.mul .one (.mul .one red19234)),fun _ _ => by code_refl⟩
def entry1230 : Entry := ⟨(.moment .w (.raw [1,3,1,2])),(.mul .one red19426),fun _ _ => by code_refl⟩
def entry1231 : Entry := ⟨(.moment .w (.raw [1,3,1,3])),(.mul .one red19595),fun _ _ => by code_refl⟩
def entry1232 : Entry := ⟨(.moment .w (.raw [1,3,1])),(.mul .one red2471),fun _ _ => by code_refl⟩
def entry1233 : Entry := ⟨(.moment .w (.raw [1,3,2,2])),(.mul .one (.mul .one red19618)),fun _ _ => by code_refl⟩
def entry1234 : Entry := ⟨(.moment .w (.raw [1,3,2])),(.mul .one (.mul .one red19544)),fun _ _ => by code_refl⟩
def entry1235 : Entry := ⟨(.moment .w (.raw [1,3,3])),(.mul .one (.mul .one red19636)),fun _ _ => by code_refl⟩
def entry1236 : Entry := ⟨(.moment .w (.raw [1,3,4])),(.mul .one (.mul .one red19654)),fun _ _ => by code_refl⟩
def entry1237 : Entry := ⟨(.moment .w (.raw [1,3])),(.mul .one (.mul .one red2727)),fun _ _ => by code_refl⟩
def entry1238 : Entry := ⟨(.moment .w (.raw [1,4])),(.mul .one red19672),fun _ _ => by code_refl⟩
def entry1239 : Entry := ⟨(.moment .w (.raw [1])),(.mul .one (.mul .one red2527)),fun _ _ => by code_refl⟩
def entry1240 : Entry := ⟨(.moment .w (.raw [2,1,1,1,1])),(.mul .one red19011),fun _ _ => by code_refl⟩
def entry1241 : Entry := ⟨(.moment .w (.raw [2,1,1,1])),(.mul .one (.mul .one red19204)),fun _ _ => by code_refl⟩
def entry1242 : Entry := ⟨(.moment .w (.raw [2,1,1,2])),(.mul .one red19396),fun _ _ => by code_refl⟩
def entry1243 : Entry := ⟨(.moment .w (.raw [2,1,1])),(.mul .one (.mul .one red2418)),fun _ _ => by code_refl⟩
def entry1244 : Entry := ⟨(.moment .w (.raw [2,1,2])),(.mul .one (.mul .one red19526)),fun _ _ => by code_refl⟩
def entry1245 : Entry := ⟨(.moment .w (.raw [2,1,3])),(.mul .one (.mul .one red19544)),fun _ _ => by code_refl⟩
def entry1246 : Entry := ⟨(.moment .w (.raw [2,1])),(.mul .one (.mul .one red2706)),fun _ _ => by code_refl⟩
def entry1247 : Entry := ⟨(.moment .w (.raw [2,2,1,1,1,1])),(.mul .one (.mul .one red18955)),fun _ _ => by code_refl⟩
def entry1248 : Entry := ⟨(.moment .w (.raw [2,2,1,1,1])),(.mul .one red19174),fun _ _ => by code_refl⟩
def entry1249 : Entry := ⟨(.moment .w (.raw [2,2,1,1,2])),(.mul .one red19366),fun _ _ => by code_refl⟩
def entry1250 : Entry := ⟨(.moment .w (.raw [2,2,1,1])),(.mul .one red19396),fun _ _ => by code_refl⟩
def entry1251 : Entry := ⟨(.moment .w (.raw [2,2,1,2])),(.mul .one (.mul .one red19508)),fun _ _ => by code_refl⟩
def entry1252 : Entry := ⟨(.moment .w (.raw [2,2,1,3])),(.mul .one (.mul .one red19618)),fun _ _ => by code_refl⟩
def entry1253 : Entry := ⟨(.moment .w (.raw [2,2,1])),(.mul .one (.mul .one red19526)),fun _ _ => by code_refl⟩
def entry1254 : Entry := ⟨(.moment .w (.raw [2,2,2,2])),(.mul .one red19690),fun _ _ => by code_refl⟩
def entry1255 : Entry := ⟨(.moment .w (.raw [2,2,2])),(.mul .one red19702),fun _ _ => by code_refl⟩
def entry1256 : Entry := ⟨(.moment .w (.raw [2,2,3])),(.mul .one red19714),fun _ _ => by code_refl⟩
def entry1257 : Entry := ⟨(.moment .w (.raw [2,2,4])),(.mul .one red19726),fun _ _ => by code_refl⟩
def entry1258 : Entry := ⟨(.moment .w (.raw [2,2])),(.mul .one (.mul .one red2767)),fun _ _ => by code_refl⟩
def entry1259 : Entry := ⟨(.moment .w (.raw [2,3])),(.mul .one red2788),fun _ _ => by code_refl⟩
def entry1260 : Entry := ⟨(.moment .w (.raw [2,4])),(.mul .one red19740),fun _ _ => by code_refl⟩
def entry1261 : Entry := ⟨(.moment .w (.raw [2])),(.mul .one (.mul .one red2744)),fun _ _ => by code_refl⟩
def entry1262 : Entry := ⟨(.moment .w (.raw [3,1,1,1,1])),(.mul .one red19066),fun _ _ => by code_refl⟩
def entry1263 : Entry := ⟨(.moment .w (.raw [3,1,1,1])),(.mul .one (.mul .one red19234)),fun _ _ => by code_refl⟩
def entry1264 : Entry := ⟨(.moment .w (.raw [3,1,1,2])),(.mul .one red19426),fun _ _ => by code_refl⟩
def entry1265 : Entry := ⟨(.moment .w (.raw [3,1,1])),(.mul .one red2471),fun _ _ => by code_refl⟩
def entry1266 : Entry := ⟨(.moment .w (.raw [3,1,2])),(.mul .one (.mul .one red19544)),fun _ _ => by code_refl⟩
def entry1267 : Entry := ⟨(.moment .w (.raw [3,1,3])),(.mul .one (.mul .one red19636)),fun _ _ => by code_refl⟩
def entry1268 : Entry := ⟨(.moment .w (.raw [3,1])),(.mul .one (.mul .one red2727)),fun _ _ => by code_refl⟩
def entry1269 : Entry := ⟨(.moment .w (.raw [3,2,2])),(.mul .one red19714),fun _ _ => by code_refl⟩
def entry1270 : Entry := ⟨(.moment .w (.raw [3,2])),(.mul .one red2788),fun _ _ => by code_refl⟩
def entry1271 : Entry := ⟨(.moment .w (.raw [3,3])),(.mul .one red2845),fun _ _ => by code_refl⟩
def entry1272 : Entry := ⟨(.moment .w (.raw [3,4])),(.mul .one red19754),fun _ _ => by code_refl⟩
def entry1273 : Entry := ⟨(.moment .w (.raw [3])),(.mul .one (.mul .one red2805)),fun _ _ => by code_refl⟩
def entry1274 : Entry := ⟨(.moment .w (.raw [4,1,1,1,1])),(.mul .one red19121),fun _ _ => by code_refl⟩
def entry1275 : Entry := ⟨(.moment .w (.raw [4,1,1,1])),(.mul .one (.mul .one red19269)),fun _ _ => by code_refl⟩
def entry1276 : Entry := ⟨(.moment .w (.raw [4,1,1,2])),(.mul .one red19456),fun _ _ => by code_refl⟩
def entry1277 : Entry := ⟨(.moment .w (.raw [4,1,1])),(.mul .one red19483),fun _ _ => by code_refl⟩
def entry1278 : Entry := ⟨(.moment .w (.raw [4,1,2])),(.mul .one (.mul .one red19562)),fun _ _ => by code_refl⟩
def entry1279 : Entry := ⟨(.moment .w (.raw [4,1,3])),(.mul .one (.mul .one red19654)),fun _ _ => by code_refl⟩
def entry1280 : Entry := ⟨(.moment .w (.raw [4,1])),(.mul .one red19672),fun _ _ => by code_refl⟩
def entry1281 : Entry := ⟨(.moment .w (.raw [4,2,2])),(.mul .one red19726),fun _ _ => by code_refl⟩
def entry1282 : Entry := ⟨(.moment .w (.raw [4,2])),(.mul .one red19740),fun _ _ => by code_refl⟩
def entry1283 : Entry := ⟨(.moment .w (.raw [4,3])),(.mul .one red19754),fun _ _ => by code_refl⟩
def entry1284 : Entry := ⟨(.moment .w (.raw [4,4])),(.mul .one red19766),fun _ _ => by code_refl⟩
def entry1285 : Entry := ⟨(.moment .w (.raw [4])),(.mul .one (.mul .one red2863)),fun _ _ => by code_refl⟩
def entry1286 : Entry := ⟨(.moment .w (.raw [])),(.mul .one (.mul .one red2553)),fun _ _ => by code_refl⟩
def entry1287 : Entry := ⟨Dict.k7,(.mul .one red11417),fun _ _ => by code_refl⟩
def entry1288 : Entry := ⟨Dict.k10,(.mul .one red11421),fun _ _ => by code_refl⟩
def entry1289 : Entry := ⟨(.moment .w (.square .U .J)),(.mul .one red11421),fun _ _ => by code_refl⟩
def entry1290 : Entry := ⟨Dict.k13,(.mul .one red11425),fun _ _ => by code_refl⟩
def entry1291 : Entry := ⟨Dict.k119,(.atom Dict.k119),fun _ _ => by code_refl⟩
def entry1292 : Entry := ⟨(.move 10 3),(.mul (.arg (.name .b)) (.sub red11170 (.mul red3404 red2245))),fun _ _ => by code_refl⟩
def entry1293 : Entry := ⟨(.move 10 4),red11124,fun _ _ => by code_refl⟩
def entry1294 : Entry := ⟨Dict.k114,(.atom Dict.k114),fun _ _ => by code_refl⟩
def entry1295 : Entry := ⟨Dict.k115,(.atom Dict.k115),fun _ _ => by code_refl⟩
def entry1296 : Entry := ⟨Dict.k116,(.atom Dict.k116),fun _ _ => by code_refl⟩
def entry1297 : Entry := ⟨Dict.k117,(.atom Dict.k117),fun _ _ => by code_refl⟩
def entry1298 : Entry := ⟨Dict.k118,(.atom Dict.k118),fun _ _ => by code_refl⟩
def entry1299 : Entry := ⟨Dict.k129,(.atom Dict.k129),fun _ _ => by code_refl⟩
def entry1300 : Entry := ⟨Dict.k130,(.atom Dict.k130),fun _ _ => by code_refl⟩
def entry1301 : Entry := ⟨(.move 11 3),(.mul (.arg (.name .b)) (.sub (.add (.mul (.sub .one (.arg (.name .B))) red3658) (.mul (.arg (.name .B)) red17894)) (.mul red3404 red2374))),fun _ _ => by code_refl⟩
def entry1302 : Entry := ⟨(.move 11 4),(.add (.mul (.sub .one (.arg (.name .B))) red3308) (.mul (.arg (.name .B)) red17846)),fun _ _ => by code_refl⟩
def entry1303 : Entry := ⟨Dict.k124,(.atom Dict.k124),fun _ _ => by code_refl⟩
def entry1304 : Entry := ⟨Dict.k125,(.atom Dict.k125),fun _ _ => by code_refl⟩
def entry1305 : Entry := ⟨Dict.k126,(.atom Dict.k126),fun _ _ => by code_refl⟩
def entry1306 : Entry := ⟨Dict.k127,(.atom Dict.k127),fun _ _ => by code_refl⟩
def entry1307 : Entry := ⟨Dict.k128,(.atom Dict.k128),fun _ _ => by code_refl⟩
def entry1308 : Entry := ⟨(.move 3 3),(.mul (.arg (.name .b)) (.sub (.add (.mul (.sub .one (.arg (.name .B))) red3759) (.mul (.arg (.name .B)) red11180)) (.mul red3404 red2557))),fun _ _ => by code_refl⟩
def entry1309 : Entry := ⟨(.move 4 3),(.mul (.arg (.name .b)) (.sub red11180 (.mul red3404 (.mul .one (.mul .one red2310))))),fun _ _ => by code_refl⟩

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup15

/- Erdos1020General/CodeLookup16.lean -/
section FileCodeLookup16
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def entry1310 : Entry := ⟨(.move 4 4),red11134,fun _ _ => by code_refl⟩
def entry1311 : Entry := ⟨(.move 5 3),(.mul (.arg (.name .b)) (.sub red11162 (.mul red3404 red2562))),fun _ _ => by code_refl⟩
def entry1312 : Entry := ⟨(.move 5 4),red11116,fun _ _ => by code_refl⟩
def entry1313 : Entry := ⟨Dict.k83,(.atom Dict.k83),fun _ _ => by code_refl⟩
def entry1314 : Entry := ⟨(.move 6 3),(.mul (.arg (.name .b)) (.sub red11150 (.mul red3404 red2605))),fun _ _ => by code_refl⟩
def entry1315 : Entry := ⟨(.move 6 4),red11104,fun _ _ => by code_refl⟩
def entry1316 : Entry := ⟨Dict.k86,(.atom Dict.k86),fun _ _ => by code_refl⟩
def entry1317 : Entry := ⟨Dict.k87,(.atom Dict.k87),fun _ _ => by code_refl⟩
def entry1318 : Entry := ⟨(.move 7 3),(.mul (.arg (.name .b)) (.sub (.add (.mul (.sub .one (.arg (.name .B))) red3696) (.mul (.arg (.name .B)) red17909)) (.mul red3404 red2543))),fun _ _ => by code_refl⟩
def entry1319 : Entry := ⟨(.move 7 4),red17808,fun _ _ => by code_refl⟩
def entry1320 : Entry := ⟨Dict.k92,(.atom Dict.k92),fun _ _ => by code_refl⟩
def entry1321 : Entry := ⟨Dict.k93,(.atom Dict.k93),fun _ _ => by code_refl⟩
def entry1322 : Entry := ⟨Dict.k94,(.atom Dict.k94),fun _ _ => by code_refl⟩
def entry1323 : Entry := ⟨(.move 8 3),(.mul (.arg (.name .b)) (.sub (.add (.mul (.sub .one (.arg (.name .B))) red3721) (.mul (.arg (.name .B)) red17919)) (.mul red3404 red2755))),fun _ _ => by code_refl⟩
def entry1324 : Entry := ⟨(.move 8 4),red17815,fun _ _ => by code_refl⟩
def entry1325 : Entry := ⟨Dict.k99,(.atom Dict.k99),fun _ _ => by code_refl⟩
def entry1326 : Entry := ⟨Dict.k100,(.atom Dict.k100),fun _ _ => by code_refl⟩
def entry1327 : Entry := ⟨Dict.k101,(.atom Dict.k101),fun _ _ => by code_refl⟩
def entry1328 : Entry := ⟨Dict.k102,(.atom Dict.k102),fun _ _ => by code_refl⟩
def entry1329 : Entry := ⟨(.move 9 3),(.mul (.arg (.name .b)) (.sub (.add (.mul (.sub .one (.arg (.name .B))) red3733) (.mul (.arg (.name .B)) red17924)) (.mul red3404 red2816))),fun _ _ => by code_refl⟩
def entry1330 : Entry := ⟨(.move 9 4),red17822,fun _ _ => by code_refl⟩
def entry1331 : Entry := ⟨Dict.k107,(.atom Dict.k107),fun _ _ => by code_refl⟩
def entry1332 : Entry := ⟨Dict.k108,(.atom Dict.k108),fun _ _ => by code_refl⟩
def entry1333 : Entry := ⟨Dict.k109,(.atom Dict.k109),fun _ _ => by code_refl⟩
def entry1334 : Entry := ⟨Dict.k110,(.atom Dict.k110),fun _ _ => by code_refl⟩
def entry1335 : Entry := ⟨Dict.k111,(.atom Dict.k111),fun _ _ => by code_refl⟩
def entry1336 : Entry := ⟨Dict.k271,(.atom Dict.k271),fun _ _ => by code_refl⟩
def entry1337 : Entry := ⟨Dict.k272,(.atom Dict.k272),fun _ _ => by code_refl⟩
def entry1338 : Entry := ⟨(.power 0),(.mul red272 (.arg (.name .N))),fun _ _ => by code_refl⟩
def entry1339 : Entry := ⟨(.power 1),.zero,fun _ _ => by code_refl⟩
def entry1340 : Entry := ⟨(.power 2),(.atom Dict.k1),fun _ _ => by code_refl⟩
def entry1341 : Entry := ⟨Dict.k16,(.atom Dict.k16),fun _ _ => by code_refl⟩
def entry1342 : Entry := ⟨Dict.k17,(.atom Dict.k17),fun _ _ => by code_refl⟩
def entry1343 : Entry := ⟨Dict.k18,(.atom Dict.k18),fun _ _ => by code_refl⟩
def entry1344 : Entry := ⟨Dict.k19,(.atom Dict.k19),fun _ _ => by code_refl⟩
def entry1345 : Entry := ⟨Dict.k148,(.atom Dict.k148),fun _ _ => by code_refl⟩
def entry1346 : Entry := ⟨Dict.k164,(.atom Dict.k164),fun _ _ => by code_refl⟩
def entry1347 : Entry := ⟨Dict.k277,(.atom Dict.k277),fun _ _ => by code_refl⟩
def entry1348 : Entry := ⟨Dict.k264,(.atom Dict.k264),fun _ _ => by code_refl⟩
def entry1349 : Entry := ⟨Dict.k269,(.atom Dict.k269),fun _ _ => by code_refl⟩
def entry1350 : Entry := ⟨Dict.k270,(.atom Dict.k270),fun _ _ => by code_refl⟩
def entry1351 : Entry := ⟨(.top 0),(.mul red272 (.arg (.name .m))),fun _ _ => by code_refl⟩
def entry1352 : Entry := ⟨Dict.k263,(.atom Dict.k263),fun _ _ => by code_refl⟩
def entry1353 : Entry := ⟨Dict.k266,(.atom Dict.k266),fun _ _ => by code_refl⟩
def entry1354 : Entry := ⟨Dict.k273,(.atom Dict.k273),fun _ _ => by code_refl⟩
def entry1355 : Entry := ⟨Dict.k274,(.atom Dict.k274),fun _ _ => by code_refl⟩
def entry1356 : Entry := ⟨Dict.k275,(.atom Dict.k275),fun _ _ => by code_refl⟩
def entry1357 : Entry := ⟨Dict.k276,(.atom Dict.k276),fun _ _ => by code_refl⟩
def entry1358 : Entry := ⟨Dict.k1,(.atom Dict.k1),fun _ _ => by code_refl⟩
def entry1359 : Entry := ⟨Dict.k265,(.atom Dict.k265),fun _ _ => by code_refl⟩
def entry1360 : Entry := ⟨Dict.k267,(.atom Dict.k267),fun _ _ => by code_refl⟩
def entry1361 : Entry := ⟨Dict.k268,(.atom Dict.k268),fun _ _ => by code_refl⟩

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup16

/- Erdos1020General/CodeRows00.lean -/
section FileCodeRows00
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr9 : Term Entry := (.sub (.arg (.name .N)) (.arg (.name .r)))
def expr13 : Term Entry := (.div (.mul (.arg (.name .r)) expr9) (.mul (.arg (.name .N)) (.sub (.arg (.name .N)) .one)))
def expr21 : Term Entry := (.sub (.arg (.name .B)) (.arg (.name .b)))
def expr27 : Term Entry := (.mul (.arg (.name .rho)) (.arg (.name .b)))
def expr28 : Term Entry := (.div (.mul (.neg expr21) (.sub .one (.atom entry416))) expr27)
def expr30 : Term Entry := (.mul expr28 (.arg (.name .fac)))
def expr34 : Term Entry := (.sub (.mul expr30 (.atom entry1339)) (.div (.atom entry1340) (.arg (.name .rho))))
def expr47 : Term Entry := (.add (.div (.add (.sub (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry725)) (.atom entry718)) (.mul (.atom entry863) expr34)) (.div (.sub (.mul (.sub .one (.arg (.name .B))) (.atom entry868)) (.atom entry1009)) (.arg (.name .b)))) (.sub (.arg (.name .m)) .one)) .zero)
def expr62 : Term Entry := (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry808)) (.atom entry777)) (.arg (.name .m)))
def expr63 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr62)
def expr73 : Term Entry := (.div (.add (.sub (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry718)) (.atom entry715)) (.mul (.atom entry808) expr34)) (.div (.sub (.mul (.sub .one (.arg (.name .B))) (.sub (.add (.atom entry777) expr63) (.mul (.atom entry808) (.atom entry871)))) (.atom entry1320)) (.arg (.name .b)))) (.sub (.arg (.name .m)) .one))
def expr81 : Term Entry := (.sub (.mul expr30 (.atom entry1340)) (.div (.atom entry1341) (.arg (.name .rho))))
def expr91 : Term Entry := (.add (.div (.add (.sub (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry725)) (.atom entry722)) (.mul (.atom entry863) expr81)) (.div (.sub (.mul (.sub .one (.arg (.name .B))) (.atom entry869)) (.atom entry1010)) (.arg (.name .b)))) (.sub (.arg (.name .m)) .one)) .zero)
def expr107 : Term Entry := (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry777)) (.atom entry759)) (.arg (.name .m)))
def expr108 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr107)
def expr117 : Term Entry := (.div (.add (.sub (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry715)) (.atom entry713)) (.mul (.atom entry777) expr34)) (.div (.sub (.mul (.sub .one (.arg (.name .B))) (.sub (.add (.atom entry759) expr108) (.mul (.atom entry777) (.atom entry871)))) (.atom entry1321)) (.arg (.name .b)))) (.sub (.arg (.name .m)) .one))
def expr126 : Term Entry := (.div (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry808)) (.atom entry815)) (.arg (.name .m)))
def expr127 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr126)
def expr137 : Term Entry := (.div (.add (.sub (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry718)) (.atom entry720)) (.mul (.atom entry808) expr81)) (.div (.sub (.mul (.sub .one (.arg (.name .B))) (.sub (.add (.atom entry815) expr127) (.mul (.atom entry808) (.atom entry872)))) (.atom entry1325)) (.arg (.name .b)))) (.sub (.arg (.name .m)) .one))
def expr155 : Term Entry := (.add (.div (.add (.sub (.sub (.mul (.div (.atom entry1341) expr13) (.atom entry725)) (.atom entry723)) (.mul (.atom entry863) (.sub (.mul expr30 (.atom entry1341)) (.div (.atom entry1342) (.arg (.name .rho)))))) (.div (.sub (.mul (.sub .one (.arg (.name .B))) (.atom entry870)) (.atom entry1011)) (.arg (.name .b)))) (.sub (.arg (.name .m)) .one)) .zero)
def expr158 : Term Entry := (.add expr117 (.add expr137 (.add expr137 expr155)))
def expr176 : Term Entry := (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry833)) (.atom entry791)) (.arg (.name .m)))
def expr177 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr176)
def expr187 : Term Entry := (.add (.div (.add (.sub (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry722)) (.atom entry716)) (.mul (.atom entry833) expr34)) (.div (.sub (.mul (.sub .one (.arg (.name .B))) (.sub (.add (.atom entry791) expr177) (.mul (.atom entry833) (.atom entry871)))) (.atom entry1296)) (.arg (.name .b)))) (.sub (.arg (.name .m)) .one)) expr155)
def eqRows0 : List (Term Entry) := [
  (.sub (.sub (.atom entry1174) (.atom entry718)) (.mul (.div .one (.arg (.name .r))) (.add .zero expr47))), (.sub (.sub (.atom entry1171) (.atom entry715)) (.mul (.div .one (.arg (.name .r))) (.add .zero (.add expr73 (.add expr73 expr91))))),
  (.sub (.sub (.atom entry1169) (.atom entry713)) (.mul (.div .one (.arg (.name .r))) (.add .zero (.add expr117 (.add expr117 (.add expr137 expr158)))))), (.sub (.sub (.atom entry1172) (.atom entry716)) (.mul (.div .one (.arg (.name .r))) (.add .zero (.add expr137 expr187)))),
  (.sub (.sub (.atom entry1178) (.atom entry722)) (.mul (.div .one (.arg (.name .r))) (.add .zero expr91))), (.sub (.sub (.atom entry1179) (.atom entry723)) (.mul (.div .one (.arg (.name .r))) (.add .zero expr155)))]
def eqRows : List (Term Entry) :=
  eqRows0
def expr202 : Term Entry := (.pow (.sub .one (.arg (.name .B))) 2)
def expr205 : Term Entry := (.add (.sub .one (.arg (.name .b))) (.mul (.arg (.name .b)) (.atom entry416)))
def expr207 : Term Entry := (.mul expr205 (.sub .one expr205))
def expr211 : Term Entry := (.mul (.mul (.nat 2) (.sub .one (.arg (.name .B)))) (.arg (.name .B)))
def expr212 : Term Entry := (.mul (.sub .one (.arg (.name .b))) (.sub .one (.atom entry416)))
def expr213 : Term Entry := (.mul expr212 (.sub .one expr205))
def expr217 : Term Entry := (.sub .one (.div .one (.arg (.name .r))))
def expr220 : Term Entry := (.sub .one (.mul (.div .one (.arg (.name .m))) (.div .one (.arg (.name .r)))))
def expr224 : Term Entry := (.mul (.mul (.mul expr217 expr220) expr212) (.sub .one expr212))
def expr229 : Term Entry := (.mul (.pow (.arg (.name .b)) 2) (.atom entry1358))
def expr236 : Term Entry := (.div (.sub (.mul (.arg (.name .b)) (.atom entry1239)) (.mul (.arg (.name .B)) (.atom entry492))) (.sub .one (.arg (.name .B))))
def expr259 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub expr187 (.add expr137 expr155)))
def expr263 : Term Entry := (.mul (.arg (.name .Cu)) (.arg (.name .Cu)))
def expr271 : Term Entry := (.mul (.arg (.name .Ju)) (.arg (.name .Ju)))
def expr277 : Term Entry := (.mul (.mul (.nat 2) (.arg (.name .Ju))) (.arg (.name .Cu)))
def expr279 : Term Entry := (.sub (.arg (.name .Cu)) (.arg (.name .Ju)))
def baseRows6 : List (Term Entry) := [
  (.sub (.add (.add (.mul expr202 expr207) (.mul expr211 expr213)) (.mul (.pow (.arg (.name .B)) 2) expr224)) expr229), expr236,
  (.sub (.sub expr229 (.mul (.div (.nat 3) (.nat 400)) (.div .one (.arg (.name .m))))) (.mul (.div (.nat 11) (.nat 100)) (.atom entry416))), (.sub (.mul (.sub .one (.arg (.name .B))) (.atom entry1181)) (.mul expr27 (.atom entry1290))),
  (.sub (.mul (.sub .one (.arg (.name .B))) (.atom entry1044)) (.mul expr27 (.atom entry1153))), (.sub (.sub (.atom entry1179) expr155) (.mul (.nat 3) expr259)),
  (.add (.sub (.mul expr263 (.sub (.atom entry1174) expr47)) (.mul (.arg (.name .Cu)) (.sub (.atom entry1178) expr91))) expr259), (.add (.add (.mul expr271 (.sub (.atom entry1174) expr47)) (.mul (.arg (.name .Ju)) (.sub (.atom entry1178) expr91))) expr259),
  (.sub (.add (.mul expr277 (.sub (.atom entry1174) expr47)) (.mul expr279 (.sub (.atom entry1178) expr91))) (.mul (.nat 2) expr259)), (.sub expr212 (.div (.nat 33) (.nat 125)))]
def baseRows : List (Term Entry) :=
  baseRows6
def expr292 : Term Entry := (.div (.sub (.sub expr229 (.mul expr211 expr236)) (.mul (.pow (.arg (.name .B)) 2) (.atom entry492))) expr202)
def expr294 : Term Entry := (.div (.add expr292 expr292) (.nat 2))
def expr296 : Term Entry := (.div (.add expr236 expr236) (.nat 2))
def expr298 : Term Entry := (.div (.add (.atom entry492) (.atom entry492)) (.nat 2))
def expr308 : Term Entry := (.sub (.div (.sub (.mul (.arg (.name .b)) (.sub (.atom entry649) (.mul expr28 (.atom entry697)))) (.mul (.arg (.name .B)) (.atom entry637))) (.sub .one (.arg (.name .B)))) expr292)
def expr312 : Term Entry := (.add expr308 (.mul (.arg (.name .lo)) (.sub expr207 expr292)))
def expr314 : Term Entry := (.div (.add expr312 expr312) (.nat 2))
def expr317 : Term Entry := (.mul (.arg (.name .lo)) (.sub expr213 expr236))
def expr327 : Term Entry := (.sub (.div (.sub (.mul (.arg (.name .b)) (.sub (.atom entry1181) (.mul expr28 (.atom entry1286)))) (.mul (.arg (.name .B)) (.atom entry1167))) (.sub .one (.arg (.name .B)))) expr236)
def expr330 : Term Entry := (.div (.add (.add (.sub (.atom entry637) expr236) expr317) (.add expr327 expr317)) (.nat 2))
def expr331 : Term Entry := (.sub (.atom entry1167) (.atom entry492))
def expr334 : Term Entry := (.add expr331 (.mul (.arg (.name .lo)) (.sub expr224 (.atom entry492))))
def expr336 : Term Entry := (.div (.add expr334 expr334) (.nat 2))
def expr339 : Term Entry := (.sub (.mul (.arg (.name .hi)) (.sub expr207 expr292)) expr308)
def expr341 : Term Entry := (.div (.add expr339 expr339) (.nat 2))
def expr342 : Term Entry := (.mul (.arg (.name .hi)) (.sub expr213 expr236))
def expr346 : Term Entry := (.div (.add (.sub expr342 (.sub (.atom entry637) expr236)) (.sub expr342 expr327)) (.nat 2))
def expr348 : Term Entry := (.sub (.mul (.arg (.name .hi)) (.sub expr224 (.atom entry492))) expr331)
def expr350 : Term Entry := (.div (.add expr348 expr348) (.nat 2))
def expr351 : Term Entry := (.sub (.arg (.name .hi)) (.arg (.name .lo)))
def expr353 : Term Entry := (.mul (.arg (.name .lo)) (.arg (.name .hi)))
def expr365 : Term Entry := (.div (.sub (.mul (.arg (.name .b)) (.atom entry874)) (.mul (.arg (.name .B)) (.atom entry873))) (.sub .one (.arg (.name .B))))
def expr371 : Term Entry := (.sub (.div (.sub (.sub (.mul (.pow (.arg (.name .b)) 2) (.sub (.atom entry875) (.pow expr28 2))) (.mul expr211 expr365)) (.mul (.pow (.arg (.name .B)) 2) (.atom entry873))) expr202) expr292)
def expr372 : Term Entry := (.sub (.add (.mul expr351 expr308) (.mul expr353 (.sub expr207 expr292))) expr371)
def expr376 : Term Entry := (.mul expr353 (.sub expr213 expr236))
def expr388 : Term Entry := (.sub (.atom entry873) (.atom entry492))
def expr389 : Term Entry := (.sub (.add (.mul expr351 expr331) (.mul expr353 (.sub expr224 (.atom entry492)))) expr388)
def baseBlocks16 : List (Term Entry) := [
  expr294, expr296,
  expr298, expr314,
  expr330, expr336,
  expr341, expr346,
  expr350, (.div (.add expr372 expr372) (.nat 2)),
  (.div (.add (.sub (.add (.mul expr351 (.sub (.atom entry637) expr236)) expr376) (.sub expr365 expr236)) (.sub (.add (.mul expr351 expr327) expr376) (.sub expr365 expr236))) (.nat 2)), (.div (.add expr389 expr389) (.nat 2)),
  (.div (.add (.sub expr207 expr292) (.sub expr207 expr292)) (.nat 2)), (.div (.add (.sub expr213 expr236) (.sub expr213 expr236)) (.nat 2)),
  (.div (.add (.sub expr224 (.atom entry492)) (.sub expr224 (.atom entry492))) (.nat 2)), (.div (.add expr308 expr308) (.nat 2)),
  (.div (.add expr327 expr327) (.nat 2)), (.div (.add expr371 expr371) (.nat 2)),
  (.div (.add (.sub (.atom entry637) expr236) (.sub (.atom entry637) expr236)) (.nat 2)), (.div (.add expr331 expr331) (.nat 2)),
  (.div (.add (.sub expr365 expr236) (.sub expr365 expr236)) (.nat 2)), (.div (.add expr388 expr388) (.nat 2)),
  (.div (.add (.atom entry417) (.atom entry417)) (.nat 2)), (.div (.add (.atom entry418) (.atom entry418)) (.nat 2))]
def baseBlocks40 : List (Term Entry) := [
  (.div (.add (.atom entry419) (.atom entry419)) (.nat 2)), (.div (.add (.atom entry443) (.atom entry443)) (.nat 2)),
  (.div (.add (.atom entry444) (.atom entry444)) (.nat 2)), (.div (.add (.atom entry445) (.atom entry445)) (.nat 2)),
  (.div (.add (.atom entry447) (.atom entry447)) (.nat 2)), (.div (.add (.atom entry448) (.atom entry448)) (.nat 2)),
  (.div (.add (.atom entry449) (.atom entry449)) (.nat 2)), (.div (.add (.atom entry451) (.atom entry451)) (.nat 2)),
  (.div (.add (.atom entry452) (.atom entry452)) (.nat 2)), (.div (.add (.atom entry453) (.atom entry453)) (.nat 2)),
  (.div (.add (.atom entry454) (.atom entry454)) (.nat 2)), (.div (.add (.atom entry456) (.atom entry456)) (.nat 2)),
  (.div (.add (.atom entry457) (.atom entry457)) (.nat 2)), (.div (.add (.atom entry458) (.atom entry458)) (.nat 2)),
  (.div (.add (.atom entry459) (.atom entry459)) (.nat 2)), (.div (.add (.atom entry460) (.atom entry460)) (.nat 2)),
  (.div (.add (.atom entry462) (.atom entry462)) (.nat 2)), (.div (.add (.atom entry463) (.atom entry463)) (.nat 2)),
  (.div (.add (.atom entry464) (.atom entry464)) (.nat 2)), (.div (.add (.atom entry465) (.atom entry465)) (.nat 2)),
  (.div (.add (.atom entry466) (.atom entry466)) (.nat 2)), (.div (.add (.atom entry467) (.atom entry467)) (.nat 2)),
  (.div (.add (.atom entry469) (.atom entry469)) (.nat 2)), (.div (.add (.atom entry470) (.atom entry470)) (.nat 2))]
def baseBlocks64 : List (Term Entry) := [
  (.div (.add (.atom entry471) (.atom entry471)) (.nat 2)), (.div (.add (.atom entry472) (.atom entry472)) (.nat 2)),
  (.div (.add (.atom entry473) (.atom entry473)) (.nat 2)), (.div (.add (.atom entry474) (.atom entry474)) (.nat 2)),
  (.div (.add (.atom entry475) (.atom entry475)) (.nat 2)), (.div (.add (.atom entry477) (.atom entry477)) (.nat 2)),
  (.div (.add (.atom entry478) (.atom entry478)) (.nat 2)), (.div (.add (.atom entry479) (.atom entry479)) (.nat 2)),
  (.div (.add (.atom entry480) (.atom entry480)) (.nat 2)), (.div (.add (.atom entry481) (.atom entry481)) (.nat 2)),
  (.div (.add (.atom entry482) (.atom entry482)) (.nat 2)), (.div (.add (.atom entry483) (.atom entry483)) (.nat 2)),
  (.div (.add (.atom entry484) (.atom entry484)) (.nat 2)), (.div (.add (.atom entry486) (.atom entry486)) (.nat 2)),
  (.div (.add (.atom entry487) (.atom entry487)) (.nat 2)), (.div (.add (.atom entry488) (.atom entry488)) (.nat 2)),
  (.div (.add (.atom entry489) (.atom entry489)) (.nat 2)), (.div (.add (.atom entry490) (.atom entry490)) (.nat 2)),
  (.div (.add (.atom entry491) (.atom entry491)) (.nat 2)), (.div (.add (.atom entry420) (.atom entry420)) (.nat 2)),
  (.div (.add (.atom entry421) (.atom entry421)) (.nat 2)), (.div (.add (.atom entry423) (.atom entry423)) (.nat 2)),
  (.div (.add (.atom entry425) (.atom entry425)) (.nat 2)), (.div (.add (.atom entry426) (.atom entry426)) (.nat 2))]
def expr612 : Term Entry := (.sub (.atom entry1308) (.atom entry446))
def expr619 : Term Entry := (.sub (.sub (.add (.atom entry1286) (.mul expr202 (.atom entry1149))) (.mul (.atom entry1016) (.atom entry1016))) (.atom entry446))
def expr621 : Term Entry := (.add expr612 (.mul (.arg (.name .lo)) expr619))
def expr626 : Term Entry := (.sub (.atom entry1309) (.atom entry450))
def expr634 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry863)) (.atom entry740)) (.arg (.name .m)))) .zero)
def expr637 : Term Entry := (.sub (.sub expr634 (.mul (.atom entry863) (.atom entry1016))) (.atom entry450))
def expr642 : Term Entry := (.sub (.sub expr634 (.mul (.atom entry1016) (.atom entry863))) (.atom entry450))
def expr648 : Term Entry := (.sub (.atom entry1310) (.atom entry451))
def expr651 : Term Entry := (.sub (.sub (.atom entry863) (.mul (.atom entry863) (.atom entry863))) (.atom entry451))
def expr653 : Term Entry := (.add expr648 (.mul (.arg (.name .lo)) expr651))
def expr658 : Term Entry := (.sub (.atom entry1311) (.atom entry455))
def expr663 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry808)) (.atom entry733)) (.arg (.name .m))))
def expr667 : Term Entry := (.sub (.sub (.add expr663 .zero) (.mul (.atom entry808) (.atom entry1016))) (.atom entry455))
def expr672 : Term Entry := (.sub (.sub (.add expr663 .zero) (.mul (.atom entry1016) (.atom entry808))) (.atom entry455))
def expr678 : Term Entry := (.sub (.atom entry1312) (.atom entry456))
def expr681 : Term Entry := (.sub (.sub (.atom entry808) (.mul (.atom entry808) (.atom entry863))) (.atom entry456))
def expr686 : Term Entry := (.sub (.sub (.atom entry808) (.mul (.atom entry863) (.atom entry808))) (.atom entry456))
def expr692 : Term Entry := (.sub (.atom entry1313) (.atom entry457))
def expr693 : Term Entry := (.mul (.atom entry808) (.atom entry808))
def expr695 : Term Entry := (.sub (.sub (.atom entry777) expr693) (.atom entry457))
def expr697 : Term Entry := (.add expr692 (.mul (.arg (.name .lo)) expr695))
def expr702 : Term Entry := (.sub (.atom entry1314) (.atom entry461))
def expr707 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry777)) (.atom entry730)) (.arg (.name .m))))
def expr711 : Term Entry := (.sub (.sub (.add expr707 .zero) (.mul (.atom entry777) (.atom entry1016))) (.atom entry461))
def expr716 : Term Entry := (.sub (.sub (.add expr707 .zero) (.mul (.atom entry1016) (.atom entry777))) (.atom entry461))
def expr722 : Term Entry := (.sub (.atom entry1315) (.atom entry462))
def expr725 : Term Entry := (.sub (.sub (.atom entry777) (.mul (.atom entry777) (.atom entry863))) (.atom entry462))
def expr730 : Term Entry := (.sub (.sub (.atom entry777) (.mul (.atom entry863) (.atom entry777))) (.atom entry462))
def baseBlocks88 : List (Term Entry) := [
  (.div (.add (.atom entry427) (.atom entry427)) (.nat 2)), (.div (.add (.atom entry428) (.atom entry428)) (.nat 2)),
  (.div (.add (.atom entry429) (.atom entry429)) (.nat 2)), (.div (.add (.atom entry430) (.atom entry430)) (.nat 2)),
  (.div (.add (.atom entry422) (.atom entry422)) (.nat 2)), (.div (.add (.atom entry431) (.atom entry431)) (.nat 2)),
  (.div (.add (.atom entry432) (.atom entry432)) (.nat 2)), (.div (.add (.atom entry435) (.atom entry435)) (.nat 2)),
  (.div (.add (.atom entry437) (.atom entry437)) (.nat 2)), (.div (.add (.atom entry438) (.atom entry438)) (.nat 2)),
  (.div (.add (.atom entry439) (.atom entry439)) (.nat 2)), (.div (.add (.atom entry440) (.atom entry440)) (.nat 2)),
  (.div (.add (.atom entry441) (.atom entry441)) (.nat 2)), (.div (.add (.atom entry442) (.atom entry442)) (.nat 2)),
  (.div (.add (.atom entry433) (.atom entry433)) (.nat 2)), (.div (.add (.atom entry434) (.atom entry434)) (.nat 2)),
  (.div (.add expr621 expr621) (.nat 2)), (.div (.add (.add expr626 (.mul (.arg (.name .lo)) expr637)) (.add expr626 (.mul (.arg (.name .lo)) expr642))) (.nat 2)),
  (.div (.add expr653 expr653) (.nat 2)), (.div (.add (.add expr658 (.mul (.arg (.name .lo)) expr667)) (.add expr658 (.mul (.arg (.name .lo)) expr672))) (.nat 2)),
  (.div (.add (.add expr678 (.mul (.arg (.name .lo)) expr681)) (.add expr678 (.mul (.arg (.name .lo)) expr686))) (.nat 2)), (.div (.add expr697 expr697) (.nat 2)),
  (.div (.add (.add expr702 (.mul (.arg (.name .lo)) expr711)) (.add expr702 (.mul (.arg (.name .lo)) expr716))) (.nat 2)), (.div (.add (.add expr722 (.mul (.arg (.name .lo)) expr725)) (.add expr722 (.mul (.arg (.name .lo)) expr730))) (.nat 2))]
def expr736 : Term Entry := (.sub (.atom entry1316) (.atom entry463))
def expr737 : Term Entry := (.mul (.atom entry777) (.atom entry808))
def expr739 : Term Entry := (.sub (.sub (.atom entry759) expr737) (.atom entry463))
def expr742 : Term Entry := (.mul (.atom entry808) (.atom entry777))
def expr744 : Term Entry := (.sub (.sub (.atom entry759) expr742) (.atom entry463))
def expr750 : Term Entry := (.sub (.atom entry1317) (.atom entry464))
def expr752 : Term Entry := (.mul (.atom entry777) (.atom entry777))
def expr754 : Term Entry := (.sub (.sub (.atom entry752) expr752) (.atom entry464))
def expr756 : Term Entry := (.add expr750 (.mul (.arg (.name .lo)) expr754))
def expr761 : Term Entry := (.sub (.atom entry1318) (.atom entry468))
def expr764 : Term Entry := (.add (.atom entry1239) (.mul expr202 (.atom entry1102)))
def expr768 : Term Entry := (.sub (.sub expr764 (.mul (.atom entry1013) (.atom entry1016))) (.atom entry468))
def expr773 : Term Entry := (.sub (.sub expr764 (.mul (.atom entry1016) (.atom entry1013))) (.atom entry468))
def expr779 : Term Entry := (.sub (.atom entry1319) (.atom entry469))
def expr782 : Term Entry := (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry863)) (.atom entry808)) (.arg (.name .m)))
def expr785 : Term Entry := (.add expr663 (.add (.mul (.div .one (.arg (.name .r))) expr782) .zero))
def expr788 : Term Entry := (.sub (.sub expr785 (.mul (.atom entry1013) (.atom entry863))) (.atom entry469))
def expr793 : Term Entry := (.sub (.sub expr785 (.mul (.atom entry863) (.atom entry1013))) (.atom entry469))
def expr798 : Term Entry := (.sub (.atom entry1320) (.atom entry470))
def expr800 : Term Entry := (.add expr707 (.add expr63 .zero))
def expr803 : Term Entry := (.sub (.sub expr800 (.mul (.atom entry1013) (.atom entry808))) (.atom entry470))
def expr808 : Term Entry := (.sub (.sub expr800 (.mul (.atom entry808) (.atom entry1013))) (.atom entry470))
def expr813 : Term Entry := (.sub (.atom entry1321) (.atom entry471))
def expr818 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry759)) (.atom entry727)) (.arg (.name .m))))
def expr820 : Term Entry := (.add expr818 (.add expr108 .zero))
def expr823 : Term Entry := (.sub (.sub expr820 (.mul (.atom entry1013) (.atom entry777))) (.atom entry471))
def expr828 : Term Entry := (.sub (.sub expr820 (.mul (.atom entry777) (.atom entry1013))) (.atom entry471))
def expr834 : Term Entry := (.sub (.atom entry1322) (.atom entry472))
def expr838 : Term Entry := (.add (.atom entry1213) (.mul expr202 (.atom entry1076)))
def expr841 : Term Entry := (.sub (.sub expr838 (.mul (.atom entry1013) (.atom entry1013))) (.atom entry472))
def expr843 : Term Entry := (.add expr834 (.mul (.arg (.name .lo)) expr841))
def expr848 : Term Entry := (.sub (.atom entry1323) (.atom entry476))
def expr852 : Term Entry := (.add (.atom entry1261) (.mul expr202 (.atom entry1124)))
def expr856 : Term Entry := (.sub (.sub expr852 (.mul (.atom entry1014) (.atom entry1016))) (.atom entry476))
def expr861 : Term Entry := (.sub (.sub expr852 (.mul (.atom entry1016) (.atom entry1014))) (.atom entry476))
def expr867 : Term Entry := (.sub (.atom entry1324) (.atom entry477))
def expr872 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry833)) (.atom entry738)) (.arg (.name .m))))
def expr875 : Term Entry := (.div (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry863)) (.atom entry833)) (.arg (.name .m)))
def expr877 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) expr875) .zero)
def expr881 : Term Entry := (.sub (.sub (.add expr872 expr877) (.mul (.atom entry1014) (.atom entry863))) (.atom entry477))
def expr886 : Term Entry := (.sub (.sub (.add expr872 expr877) (.mul (.atom entry863) (.atom entry1014))) (.atom entry477))
def expr891 : Term Entry := (.sub (.atom entry1325) (.atom entry478))
def expr898 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry791)) (.atom entry731)) (.arg (.name .m)))) (.add expr127 .zero))
def expr901 : Term Entry := (.sub (.sub expr898 (.mul (.atom entry1014) (.atom entry808))) (.atom entry478))
def expr906 : Term Entry := (.sub (.sub expr898 (.mul (.atom entry808) (.atom entry1014))) (.atom entry478))
def expr912 : Term Entry := (.sub (.atom entry1326) (.atom entry479))
def expr922 : Term Entry := (.div (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry777)) (.atom entry812)) (.arg (.name .m)))
def expr924 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) expr922) .zero)
def expr925 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry771)) (.atom entry728)) (.arg (.name .m)))) expr924)
def expr928 : Term Entry := (.sub (.sub expr925 (.mul (.atom entry1014) (.atom entry777))) (.atom entry479))
def expr933 : Term Entry := (.sub (.sub expr925 (.mul (.atom entry777) (.atom entry1014))) (.atom entry479))
def expr939 : Term Entry := (.sub (.atom entry1327) (.atom entry480))
def expr946 : Term Entry := (.sub (.sub (.add (.atom entry1246) (.mul expr202 (.atom entry1109))) (.mul (.atom entry1014) (.atom entry1013))) (.atom entry480))
def expr955 : Term Entry := (.sub (.sub (.add (.atom entry1225) (.mul expr202 (.atom entry1088))) (.mul (.atom entry1013) (.atom entry1014))) (.atom entry480))
def expr961 : Term Entry := (.sub (.atom entry1328) (.atom entry481))
def expr968 : Term Entry := (.sub (.sub (.add (.atom entry1258) (.mul expr202 (.atom entry1121))) (.mul (.atom entry1014) (.atom entry1014))) (.atom entry481))
def expr970 : Term Entry := (.add expr961 (.mul (.arg (.name .lo)) expr968))
def expr975 : Term Entry := (.sub (.atom entry1329) (.atom entry485))
def expr979 : Term Entry := (.add (.atom entry1273) (.mul expr202 (.atom entry1136)))
def expr983 : Term Entry := (.sub (.sub expr979 (.mul (.atom entry1015) (.atom entry1016))) (.atom entry485))
def expr988 : Term Entry := (.sub (.sub expr979 (.mul (.atom entry1016) (.atom entry1015))) (.atom entry485))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows00

/- Erdos1020General/CodeRows01.lean -/
section FileCodeRows01
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr994 : Term Entry := (.sub (.atom entry1330) (.atom entry486))
def expr1003 : Term Entry := (.div (.sub (.mul (.div (.atom entry1341) expr13) (.atom entry863)) (.atom entry846)) (.arg (.name .m)))
def expr1006 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry846)) (.atom entry739)) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) expr1003) .zero))
def expr1009 : Term Entry := (.sub (.sub expr1006 (.mul (.atom entry1015) (.atom entry863))) (.atom entry486))
def expr1014 : Term Entry := (.sub (.sub expr1006 (.mul (.atom entry863) (.atom entry1015))) (.atom entry486))
def expr1020 : Term Entry := (.sub (.atom entry1331) (.atom entry487))
def expr1030 : Term Entry := (.div (.sub (.mul (.div (.atom entry1341) expr13) (.atom entry808)) (.atom entry840)) (.arg (.name .m)))
def expr1033 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry803)) (.atom entry732)) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) expr1030) .zero))
def expr1036 : Term Entry := (.sub (.sub expr1033 (.mul (.atom entry1015) (.atom entry808))) (.atom entry487))
def expr1041 : Term Entry := (.sub (.sub expr1033 (.mul (.atom entry808) (.atom entry1015))) (.atom entry487))
def expr1047 : Term Entry := (.sub (.atom entry1332) (.atom entry488))
def expr1057 : Term Entry := (.div (.sub (.mul (.div (.atom entry1341) expr13) (.atom entry777)) (.atom entry837)) (.arg (.name .m)))
def expr1060 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry773)) (.atom entry729)) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) expr1057) .zero))
def expr1063 : Term Entry := (.sub (.sub expr1060 (.mul (.atom entry1015) (.atom entry777))) (.atom entry488))
def expr1068 : Term Entry := (.sub (.sub expr1060 (.mul (.atom entry777) (.atom entry1015))) (.atom entry488))
def expr1074 : Term Entry := (.sub (.atom entry1333) (.atom entry489))
def expr1081 : Term Entry := (.sub (.sub (.add (.atom entry1268) (.mul expr202 (.atom entry1131))) (.mul (.atom entry1015) (.atom entry1013))) (.atom entry489))
def expr1090 : Term Entry := (.sub (.sub (.add (.atom entry1237) (.mul expr202 (.atom entry1100))) (.mul (.atom entry1013) (.atom entry1015))) (.atom entry489))
def expr1096 : Term Entry := (.sub (.atom entry1334) (.atom entry490))
def expr1103 : Term Entry := (.sub (.sub (.add (.atom entry1270) (.mul expr202 (.atom entry1133))) (.mul (.atom entry1015) (.atom entry1014))) (.atom entry490))
def expr1112 : Term Entry := (.sub (.sub (.add (.atom entry1259) (.mul expr202 (.atom entry1122))) (.mul (.atom entry1014) (.atom entry1015))) (.atom entry490))
def expr1118 : Term Entry := (.sub (.atom entry1335) (.atom entry491))
def expr1125 : Term Entry := (.sub (.sub (.add (.atom entry1271) (.mul expr202 (.atom entry1134))) (.mul (.atom entry1015) (.atom entry1015))) (.atom entry491))
def expr1127 : Term Entry := (.add expr1118 (.mul (.arg (.name .lo)) expr1125))
def expr1132 : Term Entry := (.sub (.atom entry1292) (.atom entry424))
def expr1136 : Term Entry := (.sub (.sub (.add expr872 .zero) (.mul (.atom entry833) (.atom entry1016))) (.atom entry424))
def expr1141 : Term Entry := (.sub (.sub (.add expr872 .zero) (.mul (.atom entry1016) (.atom entry833))) (.atom entry424))
def expr1147 : Term Entry := (.sub (.atom entry1293) (.atom entry425))
def expr1150 : Term Entry := (.sub (.sub (.atom entry833) (.mul (.atom entry833) (.atom entry863))) (.atom entry425))
def expr1155 : Term Entry := (.sub (.sub (.atom entry833) (.mul (.atom entry863) (.atom entry833))) (.atom entry425))
def expr1161 : Term Entry := (.sub (.atom entry1294) (.atom entry426))
def expr1162 : Term Entry := (.mul (.atom entry833) (.atom entry808))
def expr1164 : Term Entry := (.sub (.sub (.atom entry815) expr1162) (.atom entry426))
def expr1167 : Term Entry := (.mul (.atom entry808) (.atom entry833))
def expr1169 : Term Entry := (.sub (.sub (.atom entry791) expr1167) (.atom entry426))
def expr1175 : Term Entry := (.sub (.atom entry1295) (.atom entry427))
def expr1176 : Term Entry := (.mul (.atom entry833) (.atom entry777))
def expr1178 : Term Entry := (.sub (.sub (.atom entry812) expr1176) (.atom entry427))
def expr1181 : Term Entry := (.mul (.atom entry777) (.atom entry833))
def expr1183 : Term Entry := (.sub (.sub (.atom entry771) expr1181) (.atom entry427))
def baseBlocks112 : List (Term Entry) := [
  (.div (.add (.add expr736 (.mul (.arg (.name .lo)) expr739)) (.add expr736 (.mul (.arg (.name .lo)) expr744))) (.nat 2)), (.div (.add expr756 expr756) (.nat 2)),
  (.div (.add (.add expr761 (.mul (.arg (.name .lo)) expr768)) (.add expr761 (.mul (.arg (.name .lo)) expr773))) (.nat 2)), (.div (.add (.add expr779 (.mul (.arg (.name .lo)) expr788)) (.add expr779 (.mul (.arg (.name .lo)) expr793))) (.nat 2)),
  (.div (.add (.add expr798 (.mul (.arg (.name .lo)) expr803)) (.add expr798 (.mul (.arg (.name .lo)) expr808))) (.nat 2)), (.div (.add (.add expr813 (.mul (.arg (.name .lo)) expr823)) (.add expr813 (.mul (.arg (.name .lo)) expr828))) (.nat 2)),
  (.div (.add expr843 expr843) (.nat 2)), (.div (.add (.add expr848 (.mul (.arg (.name .lo)) expr856)) (.add expr848 (.mul (.arg (.name .lo)) expr861))) (.nat 2)),
  (.div (.add (.add expr867 (.mul (.arg (.name .lo)) expr881)) (.add expr867 (.mul (.arg (.name .lo)) expr886))) (.nat 2)), (.div (.add (.add expr891 (.mul (.arg (.name .lo)) expr901)) (.add expr891 (.mul (.arg (.name .lo)) expr906))) (.nat 2)),
  (.div (.add (.add expr912 (.mul (.arg (.name .lo)) expr928)) (.add expr912 (.mul (.arg (.name .lo)) expr933))) (.nat 2)), (.div (.add (.add expr939 (.mul (.arg (.name .lo)) expr946)) (.add expr939 (.mul (.arg (.name .lo)) expr955))) (.nat 2)),
  (.div (.add expr970 expr970) (.nat 2)), (.div (.add (.add expr975 (.mul (.arg (.name .lo)) expr983)) (.add expr975 (.mul (.arg (.name .lo)) expr988))) (.nat 2)),
  (.div (.add (.add expr994 (.mul (.arg (.name .lo)) expr1009)) (.add expr994 (.mul (.arg (.name .lo)) expr1014))) (.nat 2)), (.div (.add (.add expr1020 (.mul (.arg (.name .lo)) expr1036)) (.add expr1020 (.mul (.arg (.name .lo)) expr1041))) (.nat 2)),
  (.div (.add (.add expr1047 (.mul (.arg (.name .lo)) expr1063)) (.add expr1047 (.mul (.arg (.name .lo)) expr1068))) (.nat 2)), (.div (.add (.add expr1074 (.mul (.arg (.name .lo)) expr1081)) (.add expr1074 (.mul (.arg (.name .lo)) expr1090))) (.nat 2)),
  (.div (.add (.add expr1096 (.mul (.arg (.name .lo)) expr1103)) (.add expr1096 (.mul (.arg (.name .lo)) expr1112))) (.nat 2)), (.div (.add expr1127 expr1127) (.nat 2)),
  (.div (.add (.add expr1132 (.mul (.arg (.name .lo)) expr1136)) (.add expr1132 (.mul (.arg (.name .lo)) expr1141))) (.nat 2)), (.div (.add (.add expr1147 (.mul (.arg (.name .lo)) expr1150)) (.add expr1147 (.mul (.arg (.name .lo)) expr1155))) (.nat 2)),
  (.div (.add (.add expr1161 (.mul (.arg (.name .lo)) expr1164)) (.add expr1161 (.mul (.arg (.name .lo)) expr1169))) (.nat 2)), (.div (.add (.add expr1175 (.mul (.arg (.name .lo)) expr1178)) (.add expr1175 (.mul (.arg (.name .lo)) expr1183))) (.nat 2))]
def expr1188 : Term Entry := (.sub (.atom entry1296) (.atom entry428))
def expr1195 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry815)) (.atom entry735)) (.arg (.name .m)))) (.add expr177 .zero))
def expr1198 : Term Entry := (.sub (.sub expr1195 (.mul (.atom entry833) (.atom entry1013))) (.atom entry428))
def expr1203 : Term Entry := (.sub (.sub expr1195 (.mul (.atom entry1013) (.atom entry833))) (.atom entry428))
def expr1209 : Term Entry := (.sub (.atom entry1297) (.atom entry429))
def expr1218 : Term Entry := (.div (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry833)) (.atom entry827)) (.arg (.name .m)))
def expr1220 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) expr1218) .zero)
def expr1221 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry827)) (.atom entry736)) (.arg (.name .m)))) expr1220)
def expr1224 : Term Entry := (.sub (.sub expr1221 (.mul (.atom entry833) (.atom entry1014))) (.atom entry429))
def expr1229 : Term Entry := (.sub (.sub expr1221 (.mul (.atom entry1014) (.atom entry833))) (.atom entry429))
def expr1235 : Term Entry := (.sub (.atom entry1298) (.atom entry430))
def expr1245 : Term Entry := (.div (.sub (.mul (.div (.atom entry1341) expr13) (.atom entry833)) (.atom entry842)) (.arg (.name .m)))
def expr1248 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry829)) (.atom entry737)) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) expr1245) .zero))
def expr1251 : Term Entry := (.sub (.sub expr1248 (.mul (.atom entry833) (.atom entry1015))) (.atom entry430))
def expr1256 : Term Entry := (.sub (.sub expr1248 (.mul (.atom entry1015) (.atom entry833))) (.atom entry430))
def expr1262 : Term Entry := (.sub (.atom entry1291) (.atom entry422))
def expr1263 : Term Entry := (.mul (.atom entry833) (.atom entry833))
def expr1265 : Term Entry := (.sub (.sub (.atom entry827) expr1263) (.atom entry422))
def expr1267 : Term Entry := (.add expr1262 (.mul (.arg (.name .lo)) expr1265))
def expr1272 : Term Entry := (.sub (.atom entry1301) (.atom entry436))
def expr1276 : Term Entry := (.sub (.sub expr838 (.mul (.atom entry1012) (.atom entry1016))) (.atom entry436))
def expr1281 : Term Entry := (.sub (.sub expr838 (.mul (.atom entry1016) (.atom entry1012))) (.atom entry436))
def expr1287 : Term Entry := (.sub (.atom entry1302) (.atom entry437))
def expr1290 : Term Entry := (.add expr707 (.add expr63 (.add expr63 expr877)))
def expr1293 : Term Entry := (.sub (.sub expr1290 (.mul (.atom entry1012) (.atom entry863))) (.atom entry437))
def expr1298 : Term Entry := (.sub (.sub expr1290 (.mul (.atom entry863) (.atom entry1012))) (.atom entry437))
def expr1304 : Term Entry := (.sub (.atom entry1303) (.atom entry438))
def expr1307 : Term Entry := (.add expr818 (.add expr108 (.add expr108 (.add expr127 .zero))))
def expr1308 : Term Entry := (.mul (.atom entry1012) (.atom entry808))
def expr1310 : Term Entry := (.sub (.sub expr1307 expr1308) (.atom entry438))
def expr1313 : Term Entry := (.mul (.atom entry808) (.atom entry1012))
def expr1315 : Term Entry := (.sub (.sub expr1307 expr1313) (.atom entry438))
def expr1321 : Term Entry := (.sub (.atom entry1304) (.atom entry439))
def expr1329 : Term Entry := (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry759)) (.atom entry752)) (.arg (.name .m)))
def expr1330 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr1329)
def expr1333 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry752)) (.atom entry726)) (.arg (.name .m)))) (.add expr1330 (.add expr1330 expr924)))
def expr1334 : Term Entry := (.mul (.atom entry1012) (.atom entry777))
def expr1336 : Term Entry := (.sub (.sub expr1333 expr1334) (.atom entry439))
def expr1339 : Term Entry := (.mul (.atom entry777) (.atom entry1012))
def expr1341 : Term Entry := (.sub (.sub expr1333 expr1339) (.atom entry439))
def expr1347 : Term Entry := (.sub (.atom entry1305) (.atom entry440))
def expr1351 : Term Entry := (.add (.atom entry1198) (.mul expr202 (.atom entry1061)))
def expr1354 : Term Entry := (.sub (.sub expr1351 (.mul (.atom entry1012) (.atom entry1013))) (.atom entry440))
def expr1359 : Term Entry := (.sub (.sub expr1351 (.mul (.atom entry1013) (.atom entry1012))) (.atom entry440))
def expr1365 : Term Entry := (.sub (.atom entry1306) (.atom entry441))
def expr1372 : Term Entry := (.sub (.sub (.add (.atom entry1210) (.mul expr202 (.atom entry1073))) (.mul (.atom entry1012) (.atom entry1014))) (.atom entry441))
def expr1381 : Term Entry := (.sub (.sub (.add (.atom entry1243) (.mul expr202 (.atom entry1106))) (.mul (.atom entry1014) (.atom entry1012))) (.atom entry441))
def expr1387 : Term Entry := (.sub (.atom entry1307) (.atom entry442))
def expr1394 : Term Entry := (.sub (.sub (.add (.atom entry1211) (.mul expr202 (.atom entry1074))) (.mul (.atom entry1012) (.atom entry1015))) (.atom entry442))
def expr1403 : Term Entry := (.sub (.sub (.add (.atom entry1265) (.mul expr202 (.atom entry1128))) (.mul (.atom entry1015) (.atom entry1012))) (.atom entry442))
def expr1409 : Term Entry := (.sub (.atom entry1299) (.atom entry433))
def expr1418 : Term Entry := (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry815)) (.atom entry784)) (.arg (.name .m)))
def expr1419 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr1418)
def expr1422 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry812)) (.atom entry734)) (.arg (.name .m)))) (.add expr1419 (.add expr1419 expr1220)))
def expr1423 : Term Entry := (.mul (.atom entry1012) (.atom entry833))
def expr1425 : Term Entry := (.sub (.sub expr1422 expr1423) (.atom entry433))
def expr1428 : Term Entry := (.mul (.atom entry833) (.atom entry1012))
def expr1430 : Term Entry := (.sub (.sub expr1422 expr1428) (.atom entry433))
def expr1436 : Term Entry := (.sub (.atom entry1300) (.atom entry434))
def expr1441 : Term Entry := (.mul (.atom entry1012) (.atom entry1012))
def expr1443 : Term Entry := (.sub (.sub (.add (.atom entry1193) (.mul expr202 (.atom entry1056))) expr1441) (.atom entry434))
def expr1445 : Term Entry := (.add expr1436 (.mul (.arg (.name .lo)) expr1443))
def expr1449 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr619) expr612)
def expr1459 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr651) expr648)
def expr1475 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr695) expr692)
def expr1497 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr754) expr750)
def baseBlocks136 : List (Term Entry) := [
  (.div (.add (.add expr1188 (.mul (.arg (.name .lo)) expr1198)) (.add expr1188 (.mul (.arg (.name .lo)) expr1203))) (.nat 2)), (.div (.add (.add expr1209 (.mul (.arg (.name .lo)) expr1224)) (.add expr1209 (.mul (.arg (.name .lo)) expr1229))) (.nat 2)),
  (.div (.add (.add expr1235 (.mul (.arg (.name .lo)) expr1251)) (.add expr1235 (.mul (.arg (.name .lo)) expr1256))) (.nat 2)), (.div (.add expr1267 expr1267) (.nat 2)),
  (.div (.add (.add expr1272 (.mul (.arg (.name .lo)) expr1276)) (.add expr1272 (.mul (.arg (.name .lo)) expr1281))) (.nat 2)), (.div (.add (.add expr1287 (.mul (.arg (.name .lo)) expr1293)) (.add expr1287 (.mul (.arg (.name .lo)) expr1298))) (.nat 2)),
  (.div (.add (.add expr1304 (.mul (.arg (.name .lo)) expr1310)) (.add expr1304 (.mul (.arg (.name .lo)) expr1315))) (.nat 2)), (.div (.add (.add expr1321 (.mul (.arg (.name .lo)) expr1336)) (.add expr1321 (.mul (.arg (.name .lo)) expr1341))) (.nat 2)),
  (.div (.add (.add expr1347 (.mul (.arg (.name .lo)) expr1354)) (.add expr1347 (.mul (.arg (.name .lo)) expr1359))) (.nat 2)), (.div (.add (.add expr1365 (.mul (.arg (.name .lo)) expr1372)) (.add expr1365 (.mul (.arg (.name .lo)) expr1381))) (.nat 2)),
  (.div (.add (.add expr1387 (.mul (.arg (.name .lo)) expr1394)) (.add expr1387 (.mul (.arg (.name .lo)) expr1403))) (.nat 2)), (.div (.add (.add expr1409 (.mul (.arg (.name .lo)) expr1425)) (.add expr1409 (.mul (.arg (.name .lo)) expr1430))) (.nat 2)),
  (.div (.add expr1445 expr1445) (.nat 2)), (.div (.add expr1449 expr1449) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr637) expr626) (.sub (.mul (.arg (.name .hi)) expr642) expr626)) (.nat 2)), (.div (.add expr1459 expr1459) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr667) expr658) (.sub (.mul (.arg (.name .hi)) expr672) expr658)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr681) expr678) (.sub (.mul (.arg (.name .hi)) expr686) expr678)) (.nat 2)),
  (.div (.add expr1475 expr1475) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr711) expr702) (.sub (.mul (.arg (.name .hi)) expr716) expr702)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr725) expr722) (.sub (.mul (.arg (.name .hi)) expr730) expr722)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr739) expr736) (.sub (.mul (.arg (.name .hi)) expr744) expr736)) (.nat 2)),
  (.div (.add expr1497 expr1497) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr768) expr761) (.sub (.mul (.arg (.name .hi)) expr773) expr761)) (.nat 2))]
def expr1525 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr841) expr834)
def expr1559 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr968) expr961)
def expr1599 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr1125) expr1118)
def baseBlocks160 : List (Term Entry) := [
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr788) expr779) (.sub (.mul (.arg (.name .hi)) expr793) expr779)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr803) expr798) (.sub (.mul (.arg (.name .hi)) expr808) expr798)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr823) expr813) (.sub (.mul (.arg (.name .hi)) expr828) expr813)) (.nat 2)), (.div (.add expr1525 expr1525) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr856) expr848) (.sub (.mul (.arg (.name .hi)) expr861) expr848)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr881) expr867) (.sub (.mul (.arg (.name .hi)) expr886) expr867)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr901) expr891) (.sub (.mul (.arg (.name .hi)) expr906) expr891)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr928) expr912) (.sub (.mul (.arg (.name .hi)) expr933) expr912)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr946) expr939) (.sub (.mul (.arg (.name .hi)) expr955) expr939)) (.nat 2)), (.div (.add expr1559 expr1559) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr983) expr975) (.sub (.mul (.arg (.name .hi)) expr988) expr975)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1009) expr994) (.sub (.mul (.arg (.name .hi)) expr1014) expr994)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1036) expr1020) (.sub (.mul (.arg (.name .hi)) expr1041) expr1020)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1063) expr1047) (.sub (.mul (.arg (.name .hi)) expr1068) expr1047)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1081) expr1074) (.sub (.mul (.arg (.name .hi)) expr1090) expr1074)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1103) expr1096) (.sub (.mul (.arg (.name .hi)) expr1112) expr1096)) (.nat 2)),
  (.div (.add expr1599 expr1599) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1136) expr1132) (.sub (.mul (.arg (.name .hi)) expr1141) expr1132)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1150) expr1147) (.sub (.mul (.arg (.name .hi)) expr1155) expr1147)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1164) expr1161) (.sub (.mul (.arg (.name .hi)) expr1169) expr1161)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1178) expr1175) (.sub (.mul (.arg (.name .hi)) expr1183) expr1175)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1198) expr1188) (.sub (.mul (.arg (.name .hi)) expr1203) expr1188)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1224) expr1209) (.sub (.mul (.arg (.name .hi)) expr1229) expr1209)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1251) expr1235) (.sub (.mul (.arg (.name .hi)) expr1256) expr1235)) (.nat 2))]
def expr1645 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr1265) expr1262)
def expr1697 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr1443) expr1436)
def expr1701 : Term Entry := (.mul (.mul .one .one) (.atom entry1286))
def expr1703 : Term Entry := (.div (.add expr1701 expr1701) (.nat 2))
def expr1704 : Term Entry := (.mul (.mul .one .one) (.atom entry1239))
def expr1706 : Term Entry := (.div (.add expr1704 expr1704) (.nat 2))
def expr1707 : Term Entry := (.mul (.mul .one .one) (.atom entry1213))
def expr1709 : Term Entry := (.div (.add expr1707 expr1707) (.nat 2))
def expr1710 : Term Entry := (.mul (.mul .one .one) (.atom entry1198))
def expr1712 : Term Entry := (.div (.add expr1710 expr1710) (.nat 2))
def expr1713 : Term Entry := (.mul (.mul .one .one) (.atom entry1193))
def expr1715 : Term Entry := (.div (.add expr1713 expr1713) (.nat 2))
def expr1717 : Term Entry := (.mul (.mul .one .one) (.atom entry1188))
def expr1719 : Term Entry := (.div (.add expr1717 expr1717) (.nat 2))
def expr1721 : Term Entry := (.mul (.mul .one .one) (.atom entry1185))
def expr1723 : Term Entry := (.div (.add expr1721 expr1721) (.nat 2))
def expr1724 : Term Entry := (.mul (.mul .one .one) (.atom entry1225))
def expr1726 : Term Entry := (.div (.add expr1724 expr1724) (.nat 2))
def expr1729 : Term Entry := (.mul (.mul .one .one) (.atom entry1210))
def expr1731 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1220)) expr1729) (.nat 2))
def expr1735 : Term Entry := (.mul (.mul .one .one) (.atom entry1195))
def expr1737 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1217)) expr1735) (.nat 2))
def expr1741 : Term Entry := (.mul (.mul .one .one) (.atom entry1190))
def expr1743 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1215)) expr1741) (.nat 2))
def baseBlocks184 : List (Term Entry) := [
  (.div (.add expr1645 expr1645) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1276) expr1272) (.sub (.mul (.arg (.name .hi)) expr1281) expr1272)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1293) expr1287) (.sub (.mul (.arg (.name .hi)) expr1298) expr1287)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1310) expr1304) (.sub (.mul (.arg (.name .hi)) expr1315) expr1304)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1336) expr1321) (.sub (.mul (.arg (.name .hi)) expr1341) expr1321)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1354) expr1347) (.sub (.mul (.arg (.name .hi)) expr1359) expr1347)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1372) expr1365) (.sub (.mul (.arg (.name .hi)) expr1381) expr1365)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1394) expr1387) (.sub (.mul (.arg (.name .hi)) expr1403) expr1387)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1425) expr1409) (.sub (.mul (.arg (.name .hi)) expr1430) expr1409)) (.nat 2)), (.div (.add expr1697 expr1697) (.nat 2)),
  expr1703, expr1706,
  expr1709, expr1709,
  expr1712, expr1715,
  expr1712, expr1715,
  expr1719, expr1723,
  expr1726, expr1731,
  expr1737, expr1743]
def expr1745 : Term Entry := (.mul (.mul .one .one) (.atom entry1218))
def expr1747 : Term Entry := (.div (.add expr1745 expr1745) (.nat 2))
def expr1748 : Term Entry := (.mul (.mul .one .one) (.atom entry1261))
def expr1750 : Term Entry := (.div (.add expr1748 expr1748) (.nat 2))
def expr1751 : Term Entry := (.mul (.mul .one .one) (.atom entry1246))
def expr1753 : Term Entry := (.div (.add expr1751 expr1724) (.nat 2))
def expr1754 : Term Entry := (.mul (.mul .one .one) (.atom entry1243))
def expr1756 : Term Entry := (.div (.add expr1754 expr1729) (.nat 2))
def expr1760 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1241)) expr1735) (.nat 2))
def expr1764 : Term Entry := (.mul (.mul .one .one) (.atom entry1222))
def expr1766 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1244)) expr1764) (.nat 2))
def expr1767 : Term Entry := (.mul (.mul .one .one) (.atom entry1258))
def expr1769 : Term Entry := (.div (.add expr1767 expr1767) (.nat 2))
def expr1770 : Term Entry := (.mul (.mul .one .one) (.atom entry1273))
def expr1772 : Term Entry := (.div (.add expr1770 expr1770) (.nat 2))
def expr1774 : Term Entry := (.mul (.mul .one .one) (.atom entry1237))
def expr1776 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1268)) expr1774) (.nat 2))
def expr1778 : Term Entry := (.mul (.mul .one .one) (.atom entry1211))
def expr1780 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1265)) expr1778) (.nat 2))
def expr1784 : Term Entry := (.mul (.mul .one .one) (.atom entry1196))
def expr1786 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1263)) expr1784) (.nat 2))
def expr1792 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1266)) (.mul (.mul .one .one) (.atom entry1223))) (.nat 2))
def expr1796 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1270)) (.mul (.mul .one .one) (.atom entry1259))) (.nat 2))
def expr1797 : Term Entry := (.mul (.mul .one .one) (.atom entry1271))
def expr1799 : Term Entry := (.div (.add expr1797 expr1797) (.nat 2))
def expr1800 : Term Entry := (.mul (.mul .one .one) (.atom entry1181))
def expr1802 : Term Entry := (.div (.add expr1800 expr1800) (.nat 2))
def expr1803 : Term Entry := (.mul (.mul .one .one) (.atom entry1174))
def expr1805 : Term Entry := (.div (.add expr1803 expr1803) (.nat 2))
def expr1806 : Term Entry := (.mul (.mul .one .one) (.atom entry1171))
def expr1808 : Term Entry := (.div (.add expr1806 expr1806) (.nat 2))
def expr1809 : Term Entry := (.mul (.mul .one .one) (.atom entry1169))
def expr1811 : Term Entry := (.div (.add expr1809 expr1809) (.nat 2))
def expr1812 : Term Entry := (.mul (.mul .one .one) (.atom entry1172))
def expr1814 : Term Entry := (.div (.add expr1812 expr1812) (.nat 2))
def expr1815 : Term Entry := (.mul (.mul .one .one) (.atom entry1178))
def expr1817 : Term Entry := (.div (.add expr1815 expr1815) (.nat 2))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows01

/- Erdos1020General/CodeRows02.lean -/
section FileCodeRows02
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr1818 : Term Entry := (.mul (.mul .one .one) (.atom entry1179))
def expr1820 : Term Entry := (.div (.add expr1818 expr1818) (.nat 2))
def expr1821 : Term Entry := (.mul (.mul .one .one) (.atom entry1290))
def expr1823 : Term Entry := (.div (.add expr1821 expr1821) (.nat 2))
def expr1824 : Term Entry := (.mul (.mul .one .one) (.atom entry1167))
def expr1826 : Term Entry := (.div (.add expr1824 expr1824) (.nat 2))
def expr1828 : Term Entry := (.mul (.mul .one .one) (.atom entry1160))
def expr1830 : Term Entry := (.div (.add expr1828 expr1828) (.nat 2))
def baseBlocks208 : List (Term Entry) := [
  expr1747, expr1750,
  expr1753, expr1756,
  expr1760, expr1766,
  expr1769, expr1772,
  expr1776, expr1780,
  expr1786, expr1792,
  expr1796, expr1799,
  expr1802, expr1805,
  expr1808, expr1811,
  expr1814, expr1817,
  expr1820, expr1823,
  expr1826, expr1830]
def expr1832 : Term Entry := (.mul (.mul .one .one) (.atom entry1157))
def expr1834 : Term Entry := (.div (.add expr1832 expr1832) (.nat 2))
def expr1836 : Term Entry := (.mul (.mul .one .one) (.atom entry1155))
def expr1838 : Term Entry := (.div (.add expr1836 expr1836) (.nat 2))
def expr1840 : Term Entry := (.mul (.mul .one .one) (.atom entry1158))
def expr1842 : Term Entry := (.div (.add expr1840 expr1840) (.nat 2))
def expr1844 : Term Entry := (.mul (.mul .one .one) (.atom entry1164))
def expr1846 : Term Entry := (.div (.add expr1844 expr1844) (.nat 2))
def expr1848 : Term Entry := (.mul (.mul .one .one) (.atom entry1165))
def expr1850 : Term Entry := (.div (.add expr1848 expr1848) (.nat 2))
def expr1856 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1288)) (.mul (.mul .one .one) (.atom entry1289))) (.nat 2))
def expr1858 : Term Entry := (.mul (.mul .one .one) (.atom entry1287))
def expr1860 : Term Entry := (.div (.add expr1858 expr1858) (.nat 2))
def expr1862 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1286))
def expr1864 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1286))
def expr1867 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1239))
def expr1868 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1239))
def expr1870 : Term Entry := (.div (.add expr1867 expr1868) (.nat 2))
def expr1871 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1213))
def expr1872 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1213))
def expr1874 : Term Entry := (.div (.add expr1871 expr1872) (.nat 2))
def expr1878 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1198)) (.mul (.mul .one (.atom entry416)) (.atom entry1198))) (.nat 2))
def expr1879 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1225))
def expr1880 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1225))
def expr1883 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1261))
def expr1884 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1261))
def expr1886 : Term Entry := (.div (.add expr1883 expr1884) (.nat 2))
def expr1894 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1181)) (.mul (.mul .one (.atom entry416)) (.atom entry1181))) (.nat 2))
def expr1895 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1167))
def expr1896 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1167))
def expr1899 : Term Entry := (.mul (.atom entry416) (.atom entry416))
def expr1900 : Term Entry := (.mul expr1899 (.atom entry1286))
def expr1904 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1286))
def expr1906 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1286))
def expr1909 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1239))
def expr1910 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1239))
def expr1912 : Term Entry := (.div (.add expr1909 expr1910) (.nat 2))
def expr1913 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1213))
def expr1914 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1213))
def expr1916 : Term Entry := (.div (.add expr1913 expr1914) (.nat 2))
def expr1920 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1198)) (.mul (.mul .one (.atom entry1358)) (.atom entry1198))) (.nat 2))
def expr1921 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1225))
def expr1922 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1225))
def expr1925 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1261))
def expr1926 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1261))
def expr1928 : Term Entry := (.div (.add expr1925 expr1926) (.nat 2))
def baseBlocks232 : List (Term Entry) := [
  expr1834, expr1838,
  expr1842, expr1846,
  expr1850, expr1856,
  expr1860, (.div (.add expr1862 expr1864) (.nat 2)),
  expr1870, expr1874,
  expr1878, (.div (.add expr1879 expr1880) (.nat 2)),
  expr1886, (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1273)) (.mul (.mul .one (.atom entry416)) (.atom entry1273))) (.nat 2)),
  expr1894, (.div (.add expr1895 expr1896) (.nat 2)),
  (.div (.add expr1900 expr1900) (.nat 2)), (.div (.add expr1904 expr1906) (.nat 2)),
  expr1912, expr1916,
  expr1920, (.div (.add expr1921 expr1922) (.nat 2)),
  expr1928, (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1273)) (.mul (.mul .one (.atom entry1358)) (.atom entry1273))) (.nat 2))]
def expr1936 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1181)) (.mul (.mul .one (.atom entry1358)) (.atom entry1181))) (.nat 2))
def expr1937 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1167))
def expr1938 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1167))
def expr1941 : Term Entry := (.mul (.atom entry1358) (.atom entry416))
def expr1942 : Term Entry := (.mul expr1941 (.atom entry1286))
def expr1943 : Term Entry := (.mul (.atom entry416) (.atom entry1358))
def expr1944 : Term Entry := (.mul expr1943 (.atom entry1286))
def expr1947 : Term Entry := (.mul (.atom entry1358) (.atom entry1358))
def expr1948 : Term Entry := (.mul expr1947 (.atom entry1286))
def expr1951 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1193))
def expr1952 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1193))
def expr1954 : Term Entry := (.div (.add expr1951 expr1952) (.nat 2))
def expr1955 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1210))
def expr1969 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1174)) (.mul (.mul .one (.atom entry416)) (.atom entry1174))) (.nat 2))
def expr1970 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1160))
def expr1971 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1160))
def expr1974 : Term Entry := (.mul expr1899 (.atom entry1239))
def expr1977 : Term Entry := (.mul expr1943 (.atom entry1239))
def expr1978 : Term Entry := (.mul expr1941 (.atom entry1239))
def expr1981 : Term Entry := (.mul expr1899 (.atom entry1213))
def expr1983 : Term Entry := (.div (.add expr1981 expr1981) (.nat 2))
def expr1984 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1193))
def expr1985 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1193))
def expr1987 : Term Entry := (.div (.add expr1984 expr1985) (.nat 2))
def expr1988 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1210))
def expr2002 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1174)) (.mul (.mul .one (.atom entry1358)) (.atom entry1174))) (.nat 2))
def baseBlocks256 : List (Term Entry) := [
  expr1936, (.div (.add expr1937 expr1938) (.nat 2)),
  (.div (.add expr1942 expr1944) (.nat 2)), (.div (.add expr1948 expr1948) (.nat 2)),
  expr1870, expr1874,
  expr1878, expr1954,
  (.div (.add expr1955 (.mul (.mul .one (.atom entry416)) (.atom entry1220))) (.nat 2)), (.div (.add expr1879 (.mul (.mul .one (.atom entry416)) (.atom entry1246))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1237)) (.mul (.mul .one (.atom entry416)) (.atom entry1268))) (.nat 2)), expr1969,
  (.div (.add expr1970 expr1971) (.nat 2)), (.div (.add expr1974 expr1974) (.nat 2)),
  (.div (.add expr1977 expr1978) (.nat 2)), expr1983,
  expr1912, expr1916,
  expr1920, expr1987,
  (.div (.add expr1988 (.mul (.mul .one (.atom entry1358)) (.atom entry1220))) (.nat 2)), (.div (.add expr1921 (.mul (.mul .one (.atom entry1358)) (.atom entry1246))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1237)) (.mul (.mul .one (.atom entry1358)) (.atom entry1268))) (.nat 2)), expr2002]
def expr2003 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1160))
def expr2004 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1160))
def expr2009 : Term Entry := (.mul expr1947 (.atom entry1239))
def expr2012 : Term Entry := (.mul expr1941 (.atom entry1213))
def expr2013 : Term Entry := (.mul expr1943 (.atom entry1213))
def expr2015 : Term Entry := (.div (.add expr2012 expr2013) (.nat 2))
def expr2016 : Term Entry := (.mul expr1947 (.atom entry1213))
def expr2018 : Term Entry := (.div (.add expr2016 expr2016) (.nat 2))
def expr2045 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1178)) (.mul (.mul .one (.atom entry416)) (.atom entry1178))) (.nat 2))
def expr2046 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1164))
def expr2047 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1164))
def expr2050 : Term Entry := (.mul expr1899 (.atom entry1261))
def expr2053 : Term Entry := (.mul expr1943 (.atom entry1261))
def expr2054 : Term Entry := (.mul expr1941 (.atom entry1261))
def expr2065 : Term Entry := (.mul expr1899 (.atom entry1258))
def baseBlocks280 : List (Term Entry) := [
  (.div (.add expr2003 expr2004) (.nat 2)), (.div (.add expr1978 expr1977) (.nat 2)),
  (.div (.add expr2009 expr2009) (.nat 2)), expr2015,
  expr2018, expr1886,
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1246)) expr1880) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1243)) (.mul (.mul .one (.atom entry416)) (.atom entry1210))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1241)) (.mul (.mul .one (.atom entry416)) (.atom entry1195))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1244)) (.mul (.mul .one (.atom entry416)) (.atom entry1222))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1258)) (.mul (.mul .one (.atom entry416)) (.atom entry1258))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1259)) (.mul (.mul .one (.atom entry416)) (.atom entry1270))) (.nat 2)),
  expr2045, (.div (.add expr2046 expr2047) (.nat 2)),
  (.div (.add expr2050 expr2050) (.nat 2)), (.div (.add expr2053 expr2054) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry1246)) (.mul expr1899 (.atom entry1225))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry1246)) (.mul expr1941 (.atom entry1225))) (.nat 2)),
  (.div (.add expr2065 expr2065) (.nat 2)), expr1928,
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1246)) expr1922) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1243)) (.mul (.mul .one (.atom entry1358)) (.atom entry1210))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1241)) (.mul (.mul .one (.atom entry1358)) (.atom entry1195))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1244)) (.mul (.mul .one (.atom entry1358)) (.atom entry1222))) (.nat 2))]
def expr2094 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1178)) (.mul (.mul .one (.atom entry1358)) (.atom entry1178))) (.nat 2))
def expr2095 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1164))
def expr2096 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1164))
def expr2101 : Term Entry := (.mul expr1947 (.atom entry1261))
def expr2116 : Term Entry := (.mul expr1947 (.atom entry1258))
def expr2119 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1188))
def expr2120 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1188))
def expr2137 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1171)) (.mul (.mul .one (.atom entry416)) (.atom entry1171))) (.nat 2))
def expr2138 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1157))
def expr2139 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1157))
def expr2144 : Term Entry := (.mul expr1899 (.atom entry1198))
def expr2147 : Term Entry := (.mul expr1943 (.atom entry1198))
def expr2148 : Term Entry := (.mul expr1941 (.atom entry1198))
def baseBlocks304 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1258)) (.mul (.mul .one (.atom entry1358)) (.atom entry1258))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1259)) (.mul (.mul .one (.atom entry1358)) (.atom entry1270))) (.nat 2)),
  expr2094, (.div (.add expr2095 expr2096) (.nat 2)),
  (.div (.add expr2054 expr2053) (.nat 2)), (.div (.add expr2101 expr2101) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry1246)) (.mul expr1943 (.atom entry1225))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry1246)) (.mul expr1947 (.atom entry1225))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry1258)) (.mul expr1943 (.atom entry1258))) (.nat 2)), (.div (.add expr2116 expr2116) (.nat 2)),
  expr1874, expr1878,
  expr1954, (.div (.add expr2119 expr2120) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1195)) (.mul (.mul .one (.atom entry416)) (.atom entry1217))) (.nat 2)), (.div (.add expr1955 (.mul (.mul .one (.atom entry416)) (.atom entry1243))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1211)) (.mul (.mul .one (.atom entry416)) (.atom entry1265))) (.nat 2)), expr2137,
  (.div (.add expr2138 expr2139) (.nat 2)), expr1983,
  (.div (.add expr2013 expr2012) (.nat 2)), (.div (.add expr2144 expr2144) (.nat 2)),
  (.div (.add expr2147 expr2148) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry1210)) (.mul expr1899 (.atom entry1243))) (.nat 2))]
def expr2159 : Term Entry := (.mul expr1899 (.atom entry1193))
def expr2162 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1188))
def expr2163 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1188))
def expr2180 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1171)) (.mul (.mul .one (.atom entry1358)) (.atom entry1171))) (.nat 2))
def expr2181 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1157))
def expr2182 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1157))
def expr2187 : Term Entry := (.mul expr1947 (.atom entry1198))
def expr2202 : Term Entry := (.mul expr1947 (.atom entry1193))
def expr2206 : Term Entry := (.mul (.mul .one .one) (.atom entry1183))
def expr2208 : Term Entry := (.div (.add expr2206 expr2206) (.nat 2))
def expr2210 : Term Entry := (.mul (.mul .one .one) (.atom entry1186))
def expr2212 : Term Entry := (.mul (.mul .one .one) (.atom entry1214))
def baseBlocks328 : List (Term Entry) := [
  (.div (.add (.mul expr1943 (.atom entry1210)) (.mul expr1941 (.atom entry1243))) (.nat 2)), (.div (.add expr2159 expr2159) (.nat 2)),
  expr1916, expr1920,
  expr1987, (.div (.add expr2162 expr2163) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1195)) (.mul (.mul .one (.atom entry1358)) (.atom entry1217))) (.nat 2)), (.div (.add expr1988 (.mul (.mul .one (.atom entry1358)) (.atom entry1243))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1211)) (.mul (.mul .one (.atom entry1358)) (.atom entry1265))) (.nat 2)), expr2180,
  (.div (.add expr2181 expr2182) (.nat 2)), expr2015,
  expr2018, (.div (.add expr2148 expr2147) (.nat 2)),
  (.div (.add expr2187 expr2187) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry1210)) (.mul expr1943 (.atom entry1243))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry1210)) (.mul expr1947 (.atom entry1243))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry1193)) (.mul expr1943 (.atom entry1193))) (.nat 2)),
  (.div (.add expr2202 expr2202) (.nat 2)), expr1715,
  expr1719, expr1723,
  expr2208, (.div (.add expr2210 expr2212) (.nat 2))]
def expr2216 : Term Entry := (.mul (.mul .one .one) (.atom entry1240))
def expr2220 : Term Entry := (.mul (.mul .one .one) (.atom entry1191))
def expr2222 : Term Entry := (.mul (.mul .one .one) (.atom entry1262))
def expr2226 : Term Entry := (.mul (.mul .one .one) (.atom entry1168))
def expr2228 : Term Entry := (.div (.add expr2226 expr2226) (.nat 2))
def expr2230 : Term Entry := (.mul (.mul .one .one) (.atom entry1154))
def expr2232 : Term Entry := (.div (.add expr2230 expr2230) (.nat 2))
def expr2258 : Term Entry := (.mul (.mul .one .one) (.atom entry1182))
def expr2260 : Term Entry := (.div (.add expr2258 expr2258) (.nat 2))
def expr2299 : Term Entry := (.mul (.atom entry1341) (.atom entry416))
def expr2301 : Term Entry := (.mul (.atom entry416) (.atom entry1341))
def expr2305 : Term Entry := (.mul (.atom entry1341) (.atom entry1358))
def expr2307 : Term Entry := (.mul (.atom entry1358) (.atom entry1341))
def baseBlocks352 : List (Term Entry) := [
  (.div (.add expr1741 expr2216) (.nat 2)), (.div (.add expr2220 expr2222) (.nat 2)),
  expr2228, expr2232,
  (.div (.add expr1952 expr1951) (.nat 2)), (.div (.add expr1985 expr1984) (.nat 2)),
  (.div (.add expr2120 expr2119) (.nat 2)), (.div (.add expr2163 expr2162) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry1190)) (.mul (.mul (.atom entry416) .one) (.atom entry1240))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry1190)) (.mul (.mul (.atom entry1358) .one) (.atom entry1240))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry1185)) (.mul (.mul (.atom entry416) .one) (.atom entry1185))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry1185)) (.mul (.mul (.atom entry1358) .one) (.atom entry1185))) (.nat 2)),
  expr2260, (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1286)) (.mul (.mul .one (.atom entry1341)) (.atom entry1286))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1239)) (.mul (.mul .one (.atom entry1341)) (.atom entry1239))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1213)) (.mul (.mul .one (.atom entry1341)) (.atom entry1213))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1198)) (.mul (.mul .one (.atom entry1341)) (.atom entry1198))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1225)) (.mul (.mul .one (.atom entry1341)) (.atom entry1225))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1261)) (.mul (.mul .one (.atom entry1341)) (.atom entry1261))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1273)) (.mul (.mul .one (.atom entry1341)) (.atom entry1273))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1181)) (.mul (.mul .one (.atom entry1341)) (.atom entry1181))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1167)) (.mul (.mul .one (.atom entry1341)) (.atom entry1167))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry1286)) (.mul expr2301 (.atom entry1286))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry1286)) (.mul expr2307 (.atom entry1286))) (.nat 2))]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows02
