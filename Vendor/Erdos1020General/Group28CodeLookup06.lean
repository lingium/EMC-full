module

public import Vendor.Erdos1020General.Group27CodeLookup00

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/CodeLookup06.lean -/
section FileCodeLookup06
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red4551 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4547) (.add red4536 (.add red4312 (.add red3910 .zero))))
def red4034 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red2235) (.add red3979 (.add red3774 .zero)))
def red4390 : Term Key := (.sub (.mul (.div .zero red272) red4385) (.add red4382 (.add red4312 (.add red4034 .zero))))
def red4112 : Term Key := (.sub (.mul (.div .zero red272) red4107) (.add red4104 (.add red4034 (.add red3910 .zero))))
def red4562 : Term Key := (.sub (.mul (.div .zero red272) red4556) (.add red4551 (.add red4544 (.add red4390 (.add red4112 .zero)))))
def red3805 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red2232) (.add red3765 .zero))
def red4282 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red4279) (.add red4257 (.add red3805 .zero)))
def red3865 : Term Key := (.sub (.mul (.div .zero red272) red3861) (.add red3859 (.add red3805 .zero)))
def red4298 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4294) (.add red4282 (.add red4263 (.add red3865 .zero))))
def red3990 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3987) (.add red3979 (.add red3805 .zero)))
def red4290 : Term Key := (.sub (.mul (.div .zero red272) red4285) (.add red4282 (.add red4268 (.add red3990 .zero))))
def red3999 : Term Key := (.sub (.mul (.div .zero red272) red3994) (.add red3990 (.add red3985 (.add red3865 .zero))))
def red4309 : Term Key := (.sub (.mul (.div .zero red272) red4303) (.add red4298 (.add red4290 (.add red4277 (.add red3999 .zero)))))
def red3830 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red3827) (.add red3805 (.add red3772 .zero)))
def red3811 : Term Key := (.sub (.mul (.div .zero red272) red3807) (.add red3805 (.add red3783 .zero)))
def red3846 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3842) (.add red3830 (.add red3811 (.add red3781 .zero))))
def red3816 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3813) (.add red3805 (.add red3774 .zero)))
def red3838 : Term Key := (.sub (.mul (.div .zero red272) red3833) (.add red3830 (.add red3816 (.add red3794 .zero))))
def red3825 : Term Key := (.sub (.mul (.div .zero red272) red3820) (.add red3816 (.add red3811 (.add red3789 .zero))))
def red3857 : Term Key := (.sub (.mul (.div .zero red272) red3851) (.add red3846 (.add red3838 (.add red3825 (.add red3803 .zero)))))
def red4826 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red4820) (.add red4776 (.add red4701 (.add red4562 (.add red4309 (.add red3857 .zero))))))
def red4732 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red4727) (.add red4691 (.add red4551 (.add red4298 (.add red3846 .zero)))))
def red4648 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red4643) (.add red4606 (.add red4544 (.add red4290 (.add red3838 .zero)))))
def red4494 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red4489) (.add red4452 (.add red4390 (.add red4277 (.add red3825 .zero)))))
def red4216 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red4211) (.add red4174 (.add red4112 (.add red3999 (.add red3803 .zero)))))
def red4788 : Term Key := (.sub (.mul (.div .zero red272) red4781) (.add red4776 (.add red4732 (.add red4648 (.add red4494 (.add red4216 .zero))))))
def red4569 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red4565) (.add red4536 (.add red4282 (.add red3830 .zero))))
def red4346 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red4342) (.add red4312 (.add red4263 (.add red3811 .zero))))
def red3944 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red3940) (.add red3910 (.add red3865 (.add red3781 .zero))))
def red4710 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4705) (.add red4691 (.add red4569 (.add red4346 (.add red3944 .zero)))))
def red4415 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red4411) (.add red4382 (.add red4268 (.add red3816 .zero))))
def red4137 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red4133) (.add red4104 (.add red3990 (.add red3794 .zero))))
def red4616 : Term Key := (.sub (.mul (.div .zero red272) red4610) (.add red4606 (.add red4569 (.add red4415 (.add red4137 .zero)))))
def red4068 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red4064) (.add red4034 (.add red3985 (.add red3789 .zero))))
def red4462 : Term Key := (.sub (.mul (.div .zero red272) red4456) (.add red4452 (.add red4415 (.add red4346 (.add red4068 .zero)))))
def red4184 : Term Key := (.sub (.mul (.div .zero red272) red4178) (.add red4174 (.add red4137 (.add red4068 (.add red3944 .zero)))))
def red4723 : Term Key := (.sub (.mul (.div .zero red272) red4716) (.add red4710 (.add red4701 (.add red4616 (.add red4462 (.add red4184 .zero))))))
def red4004 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red4001) (.add red3979 (.add red3783 .zero)))
def red4320 : Term Key := (.sub (.mul (.div .zero red272) red4315) (.add red4312 (.add red4282 (.add red4004 .zero))))
def red3880 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red2495) (.add red3859 (.add red3774 .zero)))
def red3918 : Term Key := (.sub (.mul (.div .zero red272) red3913) (.add red3910 (.add red3880 (.add red3830 .zero))))
def red4589 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4584) (.add red4569 (.add red4544 (.add red4320 (.add red3918 .zero)))))
def red4397 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4393) (.add red4382 (.add red4282 (.add red3880 .zero))))
def red4119 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4115) (.add red4104 (.add red4004 (.add red3830 .zero))))
def red4579 : Term Key := (.sub (.mul (.div .zero red272) red4573) (.add red4569 (.add red4551 (.add red4397 (.add red4119 .zero)))))
def red4042 : Term Key := (.sub (.mul (.div .zero red272) red4037) (.add red4034 (.add red4004 (.add red3880 .zero))))
def red4408 : Term Key := (.sub (.mul (.div .zero red272) red4402) (.add red4397 (.add red4390 (.add red4320 (.add red4042 .zero)))))
def red4130 : Term Key := (.sub (.mul (.div .zero red272) red4124) (.add red4119 (.add red4112 (.add red4042 (.add red3918 .zero)))))
def red4602 : Term Key := (.sub (.mul (.div .zero red272) red4595) (.add red4589 (.add red4579 (.add red4562 (.add red4408 (.add red4130 .zero))))))
def red3868 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2509) (.add red3859 (.add red3783 .zero)))
def red3877 : Term Key := (.sub (.mul (.div .zero red272) red3872) (.add red3868 (.add red3865 (.add red3811 .zero))))
def red4366 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4361) (.add red4346 (.add red4320 (.add red4277 (.add red3877 .zero)))))
def red4327 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4323) (.add red4312 (.add red4268 (.add red3868 .zero))))
def red4020 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4016) (.add red4004 (.add red3985 (.add red3811 .zero))))
def red4356 : Term Key := (.sub (.mul (.div .zero red272) red4350) (.add red4346 (.add red4327 (.add red4298 (.add red4020 .zero)))))
def red4012 : Term Key := (.sub (.mul (.div .zero red272) red4007) (.add red4004 (.add red3990 (.add red3868 .zero))))
def red4338 : Term Key := (.sub (.mul (.div .zero red272) red4332) (.add red4327 (.add red4320 (.add red4290 (.add red4012 .zero)))))
def red4031 : Term Key := (.sub (.mul (.div .zero red272) red4025) (.add red4020 (.add red4012 (.add red3999 (.add red3877 .zero)))))
def red4379 : Term Key := (.sub (.mul (.div .zero red272) red4372) (.add red4366 (.add red4356 (.add red4338 (.add red4309 (.add red4031 .zero))))))
def red3964 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3959) (.add red3944 (.add red3918 (.add red3877 (.add red3803 .zero)))))
def red3925 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3921) (.add red3910 (.add red3868 (.add red3794 .zero))))
def red3896 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3892) (.add red3880 (.add red3865 (.add red3789 .zero))))
def red3954 : Term Key := (.sub (.mul (.div .zero red272) red3948) (.add red3944 (.add red3925 (.add red3896 (.add red3846 .zero)))))
def red3888 : Term Key := (.sub (.mul (.div .zero red272) red3883) (.add red3880 (.add red3868 (.add red3816 .zero))))
def red3936 : Term Key := (.sub (.mul (.div .zero red272) red3930) (.add red3925 (.add red3918 (.add red3888 (.add red3838 .zero)))))
def red3907 : Term Key := (.sub (.mul (.div .zero red272) red3901) (.add red3896 (.add red3888 (.add red3877 (.add red3825 .zero)))))
def red3977 : Term Key := (.sub (.mul (.div .zero red272) red3970) (.add red3964 (.add red3954 (.add red3936 (.add red3907 (.add red3857 .zero))))))
def red4854 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4847) (.add red4826 (.add red4788 (.add red4723 (.add red4602 (.add red4379 (.add red3977 .zero)))))))
def red4799 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4793) (.add red4776 (.add red4710 (.add red4589 (.add red4366 (.add red3964 .zero))))))
def red4756 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4750) (.add red4732 (.add red4701 (.add red4579 (.add red4356 (.add red3954 .zero))))))
def red4672 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4666) (.add red4648 (.add red4616 (.add red4562 (.add red4338 (.add red3936 .zero))))))
def red4518 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4512) (.add red4494 (.add red4462 (.add red4408 (.add red4309 (.add red3907 .zero))))))
def red4240 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4234) (.add red4216 (.add red4184 (.add red4130 (.add red4031 (.add red3857 .zero))))))
def red4840 : Term Key := (.sub (.mul (.div .zero red272) red4832) (.add red4826 (.add red4799 (.add red4756 (.add red4672 (.add red4518 (.add red4240 .zero)))))))
def red4625 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4620) (.add red4606 (.add red4551 (.add red4327 (.add red3925 .zero)))))
def red4471 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4466) (.add red4452 (.add red4397 (.add red4298 (.add red3896 .zero)))))
def red4193 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4188) (.add red4174 (.add red4119 (.add red4020 (.add red3846 .zero)))))
def red4744 : Term Key := (.sub (.mul (.div .zero red272) red4737) (.add red4732 (.add red4710 (.add red4625 (.add red4471 (.add red4193 .zero))))))
def red4435 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4430) (.add red4415 (.add red4390 (.add red4290 (.add red3888 .zero)))))
def red4157 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4152) (.add red4137 (.add red4112 (.add red4012 (.add red3838 .zero)))))
def red4660 : Term Key := (.sub (.mul (.div .zero red272) red4653) (.add red4648 (.add red4625 (.add red4589 (.add red4435 (.add red4157 .zero))))))
def red4088 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4083) (.add red4068 (.add red4042 (.add red3999 (.add red3825 .zero)))))
def red4506 : Term Key := (.sub (.mul (.div .zero red272) red4499) (.add red4494 (.add red4471 (.add red4435 (.add red4366 (.add red4088 .zero))))))
def red4228 : Term Key := (.sub (.mul (.div .zero red272) red4221) (.add red4216 (.add red4193 (.add red4157 (.add red4088 (.add red3964 .zero))))))
def red4814 : Term Key := (.sub (.mul (.div .zero red272) red4806) (.add red4799 (.add red4788 (.add red4744 (.add red4660 (.add red4506 (.add red4228 .zero)))))))
def red4049 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4045) (.add red4034 (.add red3990 (.add red3816 .zero))))
def red4425 : Term Key := (.sub (.mul (.div .zero red272) red4419) (.add red4415 (.add red4397 (.add red4327 (.add red4049 .zero)))))
def red4147 : Term Key := (.sub (.mul (.div .zero red272) red4141) (.add red4137 (.add red4119 (.add red4049 (.add red3925 .zero)))))
def red4638 : Term Key := (.sub (.mul (.div .zero red272) red4631) (.add red4625 (.add red4616 (.add red4579 (.add red4425 (.add red4147 .zero))))))
def red4078 : Term Key := (.sub (.mul (.div .zero red272) red4072) (.add red4068 (.add red4049 (.add red4020 (.add red3896 .zero)))))
def red4484 : Term Key := (.sub (.mul (.div .zero red272) red4477) (.add red4471 (.add red4462 (.add red4425 (.add red4356 (.add red4078 .zero))))))
def red4206 : Term Key := (.sub (.mul (.div .zero red272) red4199) (.add red4193 (.add red4184 (.add red4147 (.add red4078 (.add red3954 .zero))))))
def red4771 : Term Key := (.sub (.mul (.div .zero red272) red4763) (.add red4756 (.add red4744 (.add red4723 (.add red4638 (.add red4484 (.add red4206 .zero)))))))
def red4060 : Term Key := (.sub (.mul (.div .zero red272) red4054) (.add red4049 (.add red4042 (.add red4012 (.add red3888 .zero)))))
def red4448 : Term Key := (.sub (.mul (.div .zero red272) red4441) (.add red4435 (.add red4425 (.add red4408 (.add red4338 (.add red4060 .zero))))))
def red4170 : Term Key := (.sub (.mul (.div .zero red272) red4163) (.add red4157 (.add red4147 (.add red4130 (.add red4060 (.add red3936 .zero))))))
def red4687 : Term Key := (.sub (.mul (.div .zero red272) red4679) (.add red4672 (.add red4660 (.add red4638 (.add red4602 (.add red4448 (.add red4170 .zero)))))))
def red4101 : Term Key := (.sub (.mul (.div .zero red272) red4094) (.add red4088 (.add red4078 (.add red4060 (.add red4031 (.add red3907 .zero))))))
def red4533 : Term Key := (.sub (.mul (.div .zero red272) red4525) (.add red4518 (.add red4506 (.add red4484 (.add red4448 (.add red4379 (.add red4101 .zero)))))))
def red4255 : Term Key := (.sub (.mul (.div .zero red272) red4247) (.add red4240 (.add red4228 (.add red4206 (.add red4170 (.add red4101 (.add red3977 .zero)))))))
def red4871 : Term Key := (.sub (.mul (.div .zero red272) red4862) (.add red4854 (.add red4840 (.add red4814 (.add red4771 (.add red4687 (.add red4533 (.add red4255 .zero))))))))
def red4876 : Term Key := (.mul (.arg (.prob .all .here 7)) red4840)
def red4877 : Term Key := (.mul (.arg (.prob .all .here 7)) red4814)
def red4878 : Term Key := (.mul (.arg (.prob .all .here 7)) red4771)
def red4879 : Term Key := (.mul (.arg (.prob .all .here 7)) red4687)
def red4880 : Term Key := (.mul (.arg (.prob .all .here 7)) red4533)
def red4881 : Term Key := (.mul (.arg (.prob .all .here 7)) red4255)
def red4884 : Term Key := (.mul (.arg (.prob .all .here 6)) red4799)
def red4885 : Term Key := (.mul (.arg (.prob .all .here 6)) red4756)
def red4886 : Term Key := (.mul (.arg (.prob .all .here 6)) red4672)
def red4887 : Term Key := (.mul (.arg (.prob .all .here 6)) red4518)
def red4888 : Term Key := (.mul (.arg (.prob .all .here 6)) red4240)
def red4889 : Term Key := (.mul (.arg (.prob .all .here 6)) red4788)
def red4890 : Term Key := (.mul (.arg (.prob .all .here 6)) red4744)
def red4891 : Term Key := (.mul (.arg (.prob .all .here 6)) red4660)
def red4892 : Term Key := (.mul (.arg (.prob .all .here 6)) red4506)
def red4893 : Term Key := (.mul (.arg (.prob .all .here 6)) red4228)
def red4894 : Term Key := (.mul (.arg (.prob .all .here 6)) red4723)
def red4895 : Term Key := (.mul (.arg (.prob .all .here 6)) red4638)
def red4896 : Term Key := (.mul (.arg (.prob .all .here 6)) red4484)
def red4897 : Term Key := (.mul (.arg (.prob .all .here 6)) red4206)
def red4898 : Term Key := (.mul (.arg (.prob .all .here 6)) red4602)
def red4899 : Term Key := (.mul (.arg (.prob .all .here 6)) red4448)
def red4900 : Term Key := (.mul (.arg (.prob .all .here 6)) red4170)
def red4901 : Term Key := (.mul (.arg (.prob .all .here 6)) red4379)
def red4902 : Term Key := (.mul (.arg (.prob .all .here 6)) red4101)
def red4903 : Term Key := (.mul (.arg (.prob .all .here 6)) red3977)
def red4906 : Term Key := (.mul (.arg (.prob .all .here 5)) red4732)
def red4907 : Term Key := (.mul (.arg (.prob .all .here 5)) red4648)
def red4908 : Term Key := (.mul (.arg (.prob .all .here 5)) red4494)
def red4909 : Term Key := (.mul (.arg (.prob .all .here 5)) red4216)
def red4910 : Term Key := (.mul (.arg (.prob .all .here 5)) red4710)
def red4911 : Term Key := (.mul (.arg (.prob .all .here 5)) red4625)
def red4912 : Term Key := (.mul (.arg (.prob .all .here 5)) red4471)
def red4913 : Term Key := (.mul (.arg (.prob .all .here 5)) red4193)
def red4914 : Term Key := (.mul (.arg (.prob .all .here 5)) red4589)
def red4915 : Term Key := (.mul (.arg (.prob .all .here 5)) red4435)
def red4916 : Term Key := (.mul (.arg (.prob .all .here 5)) red4157)
def red4917 : Term Key := (.mul (.arg (.prob .all .here 5)) red4366)
def red4918 : Term Key := (.mul (.arg (.prob .all .here 5)) red4088)
def red4919 : Term Key := (.mul (.arg (.prob .all .here 5)) red3964)
def red4920 : Term Key := (.mul (.arg (.prob .all .here 5)) red4701)
def red4921 : Term Key := (.mul (.arg (.prob .all .here 5)) red4616)
def red4922 : Term Key := (.mul (.arg (.prob .all .here 5)) red4462)
def red4923 : Term Key := (.mul (.arg (.prob .all .here 5)) red4184)
def red4924 : Term Key := (.mul (.arg (.prob .all .here 5)) red4579)
def red4925 : Term Key := (.mul (.arg (.prob .all .here 5)) red4425)
def red4926 : Term Key := (.mul (.arg (.prob .all .here 5)) red4147)
def red4927 : Term Key := (.mul (.arg (.prob .all .here 5)) red4356)
def red4928 : Term Key := (.mul (.arg (.prob .all .here 5)) red4078)
def red4929 : Term Key := (.mul (.arg (.prob .all .here 5)) red3954)
def red4930 : Term Key := (.mul (.arg (.prob .all .here 5)) red4562)
def red4931 : Term Key := (.mul (.arg (.prob .all .here 5)) red4408)
def red4932 : Term Key := (.mul (.arg (.prob .all .here 5)) red4130)
def red4933 : Term Key := (.mul (.arg (.prob .all .here 5)) red4338)
def red4934 : Term Key := (.mul (.arg (.prob .all .here 5)) red4060)
def red4935 : Term Key := (.mul (.arg (.prob .all .here 5)) red3936)
def red4936 : Term Key := (.mul (.arg (.prob .all .here 5)) red4309)
def red4937 : Term Key := (.mul (.arg (.prob .all .here 5)) red4031)
def red4938 : Term Key := (.mul (.arg (.prob .all .here 5)) red3907)
def red4939 : Term Key := (.mul (.arg (.prob .all .here 5)) red3857)
def red4941 : Term Key := (.mul (.arg (.prob .all .here 4)) red4606)
def red4942 : Term Key := (.mul (.arg (.prob .all .here 4)) red4452)
def red4943 : Term Key := (.mul (.arg (.prob .all .here 4)) red4174)
def red4944 : Term Key := (.mul (.arg (.prob .all .here 4)) red4569)
def red4945 : Term Key := (.mul (.arg (.prob .all .here 4)) red4415)
def red4946 : Term Key := (.mul (.arg (.prob .all .here 4)) red4137)
def red4947 : Term Key := (.mul (.arg (.prob .all .here 4)) red4346)
def red4948 : Term Key := (.mul (.arg (.prob .all .here 4)) red4068)
def red4949 : Term Key := (.mul (.arg (.prob .all .here 4)) red3944)
def red4950 : Term Key := (.mul (.arg (.prob .all .here 4)) red4551)
def red4951 : Term Key := (.mul (.arg (.prob .all .here 4)) red4397)
def red4952 : Term Key := (.mul (.arg (.prob .all .here 4)) red4119)
def red4953 : Term Key := (.mul (.arg (.prob .all .here 4)) red4327)
def red4954 : Term Key := (.mul (.arg (.prob .all .here 4)) red4049)
def red4955 : Term Key := (.mul (.arg (.prob .all .here 4)) red3925)
def red4956 : Term Key := (.mul (.arg (.prob .all .here 4)) red4298)
def red4957 : Term Key := (.mul (.arg (.prob .all .here 4)) red4020)
def red4958 : Term Key := (.mul (.arg (.prob .all .here 4)) red3896)
def red4959 : Term Key := (.mul (.arg (.prob .all .here 4)) red3846)
def red4960 : Term Key := (.mul (.arg (.prob .all .here 4)) red4544)
def red4961 : Term Key := (.mul (.arg (.prob .all .here 4)) red4390)
def red4962 : Term Key := (.mul (.arg (.prob .all .here 4)) red4112)
def red4963 : Term Key := (.mul (.arg (.prob .all .here 4)) red4320)
def red4964 : Term Key := (.mul (.arg (.prob .all .here 4)) red4042)
def red4965 : Term Key := (.mul (.arg (.prob .all .here 4)) red3918)
def red4966 : Term Key := (.mul (.arg (.prob .all .here 4)) red4290)
def red4967 : Term Key := (.mul (.arg (.prob .all .here 4)) red4012)
def red4968 : Term Key := (.mul (.arg (.prob .all .here 4)) red3888)
def red4969 : Term Key := (.mul (.arg (.prob .all .here 4)) red3838)
def red4970 : Term Key := (.mul (.arg (.prob .all .here 4)) red4277)
def red4971 : Term Key := (.mul (.arg (.prob .all .here 4)) red3999)
def red4972 : Term Key := (.mul (.arg (.prob .all .here 4)) red3877)
def red4973 : Term Key := (.mul (.arg (.prob .all .here 4)) red3825)
def red4974 : Term Key := (.mul (.arg (.prob .all .here 4)) red3803)
def red4976 : Term Key := (.mul (.arg (.prob .all .here 3)) red4382)
def red4977 : Term Key := (.mul (.arg (.prob .all .here 3)) red4104)
def red4978 : Term Key := (.mul (.arg (.prob .all .here 3)) red4312)
def red4979 : Term Key := (.mul (.arg (.prob .all .here 3)) red4034)
def red4980 : Term Key := (.mul (.arg (.prob .all .here 3)) red3910)
def red4981 : Term Key := (.mul (.arg (.prob .all .here 3)) red4282)
def red4982 : Term Key := (.mul (.arg (.prob .all .here 3)) red4004)
def red4983 : Term Key := (.mul (.arg (.prob .all .here 3)) red3880)
def red4984 : Term Key := (.mul (.arg (.prob .all .here 3)) red3830)
def red4985 : Term Key := (.mul (.arg (.prob .all .here 3)) red4268)
def red4986 : Term Key := (.mul (.arg (.prob .all .here 3)) red3990)
def red4987 : Term Key := (.mul (.arg (.prob .all .here 3)) red3868)
def red4988 : Term Key := (.mul (.arg (.prob .all .here 3)) red3816)
def red4989 : Term Key := (.mul (.arg (.prob .all .here 3)) red3794)
def red4990 : Term Key := (.mul (.arg (.prob .all .here 3)) red4263)
def red4991 : Term Key := (.mul (.arg (.prob .all .here 3)) red3985)
def red4992 : Term Key := (.mul (.arg (.prob .all .here 3)) red3865)
def red4993 : Term Key := (.mul (.arg (.prob .all .here 3)) red3811)
def red4994 : Term Key := (.mul (.arg (.prob .all .here 3)) red3789)
def red4995 : Term Key := (.mul (.arg (.prob .all .here 3)) red3781)
def red4997 : Term Key := (.mul (.arg (.prob .all .here 2)) red3979)
def red4998 : Term Key := (.mul (.arg (.prob .all .here 2)) red3859)
def red4999 : Term Key := (.mul (.arg (.prob .all .here 2)) red3805)
def red5000 : Term Key := (.mul (.arg (.prob .all .here 2)) red3783)
def red5001 : Term Key := (.mul (.arg (.prob .all .here 2)) red3774)
def red5002 : Term Key := (.mul (.arg (.prob .all .here 2)) red3772)
def red5004 : Term Key := (.add (.mul (.arg (.prob .all .here 1)) red3765) .zero)
def red5008 : Term Key := (.add red4995 (.add red5001 (.add red5002 (.add red5002 red5004))))
def red5018 : Term Key := (.add red4974 (.add red4989 (.add red4994 (.add red4995 (.add red4994 (.add red5000 (.add red5001 (.add red4995 (.add red5001 (.add red5002 red5008))))))))))
def red5043 : Term Key := (.add red4994 (.add red4974 (.add red4989 (.add red4994 (.add red4995 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 (.add red4974 (.add red4989 (.add red4994 (.add red4995 (.add red4994 (.add red5000 (.add red5001 (.add red4995 (.add red5001 (.add red5002 red5018)))))))))))))))))))))))))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup06

/- Erdos1020General/CodeLookup07.lean -/
section FileCodeLookup07
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red5055 : Term Key := (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4973 (.add red4988 (.add red4993 red5043))))))))))))
def red5080 : Term Key := (.add red4994 (.add red4974 (.add red4989 (.add red4994 (.add red4995 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 (.add red4974 (.add red4989 (.add red4994 (.add red4995 (.add red4994 (.add red5000 (.add red5001 (.add red4995 (.add red5001 (.add red5002 red5055)))))))))))))))))))))))))
def red5105 : Term Key := (.add red4993 (.add red4999 (.add red5000 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4973 (.add red4988 (.add red4993 red5080)))))))))))))))))))))))))
def red5130 : Term Key := (.add red4995 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 red5105)))))))))))))))))))))))))
def red5155 : Term Key := (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4974 (.add red4989 (.add red4994 red5130)))))))))))))))))))))))))
def red5180 : Term Key := (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4965 (.add red4980 (.add red4983 (.add red4984 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 red5155)))))))))))))))))))))))))
def red5205 : Term Key := (.add red4919 (.add red4929 (.add red4935 (.add red4938 (.add red4939 (.add red4929 (.add red4949 (.add red4955 (.add red4958 (.add red4959 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 red5180)))))))))))))))))))))))))
def red5230 : Term Key := (.add red4974 (.add red4989 (.add red4994 (.add red4995 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 (.add red4974 (.add red4989 (.add red4994 (.add red4995 (.add red4994 (.add red5000 (.add red5001 (.add red4995 (.add red5001 (.add red5002 (.add red4903 red5205)))))))))))))))))))))))))
def red5255 : Term Key := (.add red4999 (.add red5000 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4973 (.add red4988 (.add red4993 (.add red4994 red5230)))))))))))))))))))))))))
def red5280 : Term Key := (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 red5255)))))))))))))))))))))))))
def red5305 : Term Key := (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4974 (.add red4989 (.add red4994 (.add red4995 red5280)))))))))))))))))))))))))
def red5330 : Term Key := (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4965 (.add red4980 (.add red4983 (.add red4984 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 red5305)))))))))))))))))))))))))
def red5355 : Term Key := (.add red4929 (.add red4935 (.add red4938 (.add red4939 (.add red4929 (.add red4949 (.add red4955 (.add red4958 (.add red4959 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4935 red5330)))))))))))))))))))))))))
def red5380 : Term Key := (.add red4988 (.add red4993 (.add red4994 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 (.add red4903 (.add red4919 red5355)))))))))))))))))))))))))
def red5405 : Term Key := (.add red4999 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 red5380)))))))))))))))))))))))))
def red5430 : Term Key := (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4991 (.add red4997 (.add red4998 (.add red4992 (.add red4998 red5405)))))))))))))))))))))))))
def red5455 : Term Key := (.add red4986 (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4937 red5430)))))))))))))))))))))))))
def red5480 : Term Key := (.add red4964 (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4971 red5455)))))))))))))))))))))))))
def red5505 : Term Key := (.add red4934 (.add red4937 (.add red4938 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4934 (.add red4954 red5480)))))))))))))))))))))))))
def red5530 : Term Key := (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4974 (.add red4989 (.add red4994 (.add red4995 (.add red4902 (.add red4918 (.add red4928 red5505)))))))))))))))))))))))))
def red5555 : Term Key := (.add red4969 (.add red4965 (.add red4980 (.add red4983 (.add red4984 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 red5530)))))))))))))))))))))))))
def red5580 : Term Key := (.add red4939 (.add red4929 (.add red4949 (.add red4955 (.add red4958 (.add red4959 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4935 (.add red4955 (.add red4965 (.add red4968 red5555)))))))))))))))))))))))))
def red5605 : Term Key := (.add red4987 (.add red4992 (.add red4993 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4903 (.add red4919 (.add red4929 (.add red4935 (.add red4938 red5580)))))))))))))))))))))))))
def red5630 : Term Key := (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4972 red5605)))))))))))))))))))))))))
def red5655 : Term Key := (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4964 red5630)))))))))))))))))))))))))
def red5680 : Term Key := (.add red4988 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4965 (.add red4980 (.add red4983 (.add red4984 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4928 red5655)))))))))))))))))))))))))
def red5705 : Term Key := (.add red4980 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4965 (.add red4980 (.add red4983 (.add red4984 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 (.add red4987 red5680)))))))))))))))))))))))))
def red5730 : Term Key := (.add red4954 (.add red4955 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4962 (.add red4977 (.add red4979 red5705)))))))))))))))))))))))))
def red5755 : Term Key := (.add red4959 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4900 (.add red4916 (.add red4926 (.add red4932 (.add red4934 (.add red4935 (.add red4926 (.add red4946 (.add red4952 red5730)))))))))))))))))))))))))
def red5780 : Term Key := (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4903 (.add red4919 (.add red4929 (.add red4935 (.add red4938 (.add red4939 (.add red4929 (.add red4949 (.add red4955 (.add red4958 red5755)))))))))))))))))))))))))
def red5805 : Term Key := (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 red5780)))))))))))))))))))))))))
def red5830 : Term Key := (.add red4952 (.add red4954 (.add red4955 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4929 (.add red4949 (.add red4955 (.add red4958 (.add red4959 (.add red4900 (.add red4916 (.add red4926 (.add red4932 (.add red4934 (.add red4935 (.add red4926 (.add red4946 (.add red4952 (.add red4954 (.add red4955 (.add red4932 red5805)))))))))))))))))))))))))
def red5855 : Term Key := (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4903 (.add red4919 (.add red4929 (.add red4935 (.add red4938 (.add red4939 (.add red4897 (.add red4913 (.add red4923 (.add red4926 (.add red4928 (.add red4929 (.add red4923 (.add red4943 (.add red4946 (.add red4948 (.add red4949 (.add red4926 (.add red4946 red5830)))))))))))))))))))))))))
def red5880 : Term Key := (.add red4881 (.add red4888 (.add red4893 (.add red4897 (.add red4900 (.add red4902 (.add red4903 (.add red4893 (.add red4909 (.add red4913 (.add red4916 (.add red4918 (.add red4919 (.add red4897 (.add red4913 (.add red4923 (.add red4926 (.add red4928 (.add red4929 (.add red4900 (.add red4916 (.add red4926 (.add red4932 (.add red4934 (.add red4935 red5855)))))))))))))))))))))))))
def red5905 : Term Key := (.add red4994 (.add red4974 (.add red4989 (.add red4994 (.add red4995 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 (.add red4974 (.add red4989 (.add red4994 (.add red4995 (.add red4994 (.add red5000 (.add red5001 (.add red4995 (.add red5001 (.add red5002 red5880)))))))))))))))))))))))))
def red5930 : Term Key := (.add red4993 (.add red4999 (.add red5000 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4973 (.add red4988 (.add red4993 red5905)))))))))))))))))))))))))
def red5955 : Term Key := (.add red4995 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 red5930)))))))))))))))))))))))))
def red5980 : Term Key := (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4974 (.add red4989 (.add red4994 red5955)))))))))))))))))))))))))
def red6005 : Term Key := (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4965 (.add red4980 (.add red4983 (.add red4984 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 red5980)))))))))))))))))))))))))
def red6030 : Term Key := (.add red4919 (.add red4929 (.add red4935 (.add red4938 (.add red4939 (.add red4929 (.add red4949 (.add red4955 (.add red4958 (.add red4959 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 red6005)))))))))))))))))))))))))
def red6055 : Term Key := (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 (.add red4903 red6030)))))))))))))))))))))))))
def red6080 : Term Key := (.add red4998 (.add red4999 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 red6055)))))))))))))))))))))))))
def red6105 : Term Key := (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4991 (.add red4997 (.add red4998 (.add red4992 red6080)))))))))))))))))))))))))
def red6130 : Term Key := (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 red6105)))))))))))))))))))))))))
def red6155 : Term Key := (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 red6130)))))))))))))))))))))))))
def red6180 : Term Key := (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4934 red6155)))))))))))))))))))))))))
def red6205 : Term Key := (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4974 (.add red4989 (.add red4994 (.add red4995 (.add red4902 (.add red4918 red6180)))))))))))))))))))))))))
def red6230 : Term Key := (.add red4968 (.add red4969 (.add red4965 (.add red4980 (.add red4983 (.add red4984 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 red6205)))))))))))))))))))))))))
def red6255 : Term Key := (.add red4938 (.add red4939 (.add red4929 (.add red4949 (.add red4955 (.add red4958 (.add red4959 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4935 (.add red4955 (.add red4965 red6230)))))))))))))))))))))))))
def red6280 : Term Key := (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4903 (.add red4919 (.add red4929 (.add red4935 red6255)))))))))))))))))))))))))
def red6305 : Term Key := (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4971 (.add red4986 (.add red4991 (.add red4992 red6280)))))))))))))))))))))))))
def red6330 : Term Key := (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 red6305)))))))))))))))))))))))))
def red6355 : Term Key := (.add red4987 (.add red4988 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4965 (.add red4980 (.add red4983 (.add red4984 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 red6330)))))))))))))))))))))))))
def red6380 : Term Key := (.add red4979 (.add red4980 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4965 (.add red4980 (.add red4983 (.add red4984 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 red6355)))))))))))))))))))))))))
def red6405 : Term Key := (.add red4952 (.add red4954 (.add red4955 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4962 (.add red4977 red6380)))))))))))))))))))))))))
def red6430 : Term Key := (.add red4958 (.add red4959 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4900 (.add red4916 (.add red4926 (.add red4932 (.add red4934 (.add red4935 (.add red4926 (.add red4946 red6405)))))))))))))))))))))))))
def red6455 : Term Key := (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4903 (.add red4919 (.add red4929 (.add red4935 (.add red4938 (.add red4939 (.add red4929 (.add red4949 (.add red4955 red6430)))))))))))))))))))))))))
def red6480 : Term Key := (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4928 (.add red4948 (.add red4954 (.add red4957 red6455)))))))))))))))))))))))))
def red6505 : Term Key := (.add red4946 (.add red4952 (.add red4954 (.add red4955 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4929 (.add red4949 (.add red4955 (.add red4958 (.add red4959 (.add red4900 (.add red4916 (.add red4926 (.add red4932 (.add red4934 (.add red4935 (.add red4926 (.add red4946 (.add red4952 (.add red4954 (.add red4955 red6480)))))))))))))))))))))))))
def red6530 : Term Key := (.add red4935 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4903 (.add red4919 (.add red4929 (.add red4935 (.add red4938 (.add red4939 (.add red4897 (.add red4913 (.add red4923 (.add red4926 (.add red4928 (.add red4929 (.add red4923 (.add red4943 (.add red4946 (.add red4948 (.add red4949 (.add red4926 red6505)))))))))))))))))))))))))
def red6555 : Term Key := (.add red5001 (.add red4881 (.add red4888 (.add red4893 (.add red4897 (.add red4900 (.add red4902 (.add red4903 (.add red4893 (.add red4909 (.add red4913 (.add red4916 (.add red4918 (.add red4919 (.add red4897 (.add red4913 (.add red4923 (.add red4926 (.add red4928 (.add red4929 (.add red4900 (.add red4916 (.add red4926 (.add red4932 (.add red4934 red6530)))))))))))))))))))))))))
def red6580 : Term Key := (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 red6555)))))))))))))))))))))))))
def red6605 : Term Key := (.add red4998 (.add red4992 (.add red4998 (.add red4999 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 red6580)))))))))))))))))))))))))
def red6630 : Term Key := (.add red4993 (.add red4994 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4991 (.add red4997 red6605)))))))))))))))))))))))))
def red6655 : Term Key := (.add red4986 (.add red4987 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 red6630)))))))))))))))))))))))))
def red6680 : Term Key := (.add red4973 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 red6655)))))))))))))))))))))))))
def red6705 : Term Key := (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 red6680)))))))))))))))))))))))))
def red6730 : Term Key := (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4991 (.add red4997 (.add red4998 (.add red4992 (.add red4998 (.add red4999 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 red6705)))))))))))))))))))))))))
def red6755 : Term Key := (.add red4991 (.add red4997 (.add red4998 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4991 (.add red4997 (.add red4998 (.add red4992 (.add red4998 (.add red4999 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4971 (.add red4986 (.add red4991 red6730)))))))))))))))))))))))))
def red6778 : Term Key := (.add red4956 (.add red4966 (.add red4970 (.add red4971 (.add red4966 (.add red4981 (.add red4985 (.add red4986 (.add red4970 (.add red4985 (.add red4990 (.add red4991 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4970 (.add red4985 (.add red4990 (.add red4991 (.add red4990 (.add (.mul (.arg (.prob .all .here 2)) red4257) (.add red4997 red6755)))))))))))))))))))))))
def red6803 : Term Key := (.add red4985 (.add red4990 (.add red4991 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4936 red6778)))))))))))))))))))))))))
def red6828 : Term Key := (.add red4963 (.add red4966 (.add red4967 (.add red4963 (.add red4978 (.add red4981 (.add red4982 (.add red4966 (.add red4981 (.add red4985 (.add red4986 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4936 (.add red4956 (.add red4966 (.add red4970 (.add red4971 (.add red4966 (.add red4981 (.add red4985 (.add red4986 (.add red4970 red6803)))))))))))))))))))))))))
def red6853 : Term Key := (.add red4933 (.add red4936 (.add red4937 (.add red4927 (.add red4947 (.add red4953 (.add red4956 (.add red4957 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4936 (.add red4956 (.add red4966 (.add red4970 (.add red4971 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4933 (.add red4953 red6828)))))))))))))))))))))))))
def red6878 : Term Key := (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4901 (.add red4917 (.add red4927 red6853)))))))))))))))))))))))))
def red6903 : Term Key := (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4971 (.add red4986 (.add red4991 red6878)))))))))))))))))))))))))
def red6928 : Term Key := (.add red4938 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4934 (.add red4954 (.add red4964 (.add red4967 red6903)))))))))))))))))))))))))
def red6953 : Term Key := (.add red4986 (.add red4991 (.add red4992 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 red6928)))))))))))))))))))))))))
def red6978 : Term Key := (.add red4978 (.add red4981 (.add red4982 (.add red4966 (.add red4981 (.add red4985 (.add red4986 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4936 (.add red4956 (.add red4966 (.add red4970 (.add red4971 (.add red4966 (.add red4981 (.add red4985 (.add red4986 (.add red4970 (.add red4985 (.add red4990 (.add red4991 (.add red4971 red6953)))))))))))))))))))))))))
def red7003 : Term Key := (.add red4947 (.add red4953 (.add red4956 (.add red4957 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4936 (.add red4956 (.add red4966 (.add red4970 (.add red4971 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4963 red6978)))))))))))))))))))))))))
def red7028 : Term Key := (.add red4987 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4901 (.add red4917 (.add red4927 (.add red4933 (.add red4936 (.add red4937 (.add red4927 red7003)))))))))))))))))))))))))
def red7053 : Term Key := (.add red4979 (.add red4963 (.add red4978 (.add red4981 (.add red4982 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4963 (.add red4978 (.add red4981 (.add red4982 (.add red4966 (.add red4981 (.add red4985 (.add red4986 (.add red4967 (.add red4982 (.add red4986 red7028)))))))))))))))))))))))))
def red7078 : Term Key := (.add red4953 (.add red4954 (.add red4931 (.add red4951 (.add red4961 (.add red4963 (.add red4964 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4931 (.add red4951 (.add red4961 (.add red4963 (.add red4964 (.add red4961 (.add red4976 (.add red4978 red7053)))))))))))))))))))))))))
def red7103 : Term Key := (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4899 (.add red4915 (.add red4925 (.add red4931 (.add red4933 (.add red4934 (.add red4925 (.add red4945 (.add red4951 red7078)))))))))))))))))))))))))
def red7128 : Term Key := (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4936 (.add red4956 (.add red4966 (.add red4970 (.add red4971 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4928 (.add red4948 (.add red4954 (.add red4957 red7103)))))))))))))))))))))))))
def red7153 : Term Key := (.add red4951 (.add red4961 (.add red4963 (.add red4964 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4901 (.add red4917 (.add red4927 (.add red4933 (.add red4936 (.add red4937 (.add red4927 (.add red4947 (.add red4953 (.add red4956 (.add red4957 red7128)))))))))))))))))))))))))
def red7178 : Term Key := (.add red4951 (.add red4953 (.add red4954 (.add red4927 (.add red4947 (.add red4953 (.add red4956 (.add red4957 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4899 (.add red4915 (.add red4925 (.add red4931 (.add red4933 (.add red4934 (.add red4925 (.add red4945 (.add red4951 (.add red4953 (.add red4954 (.add red4931 red7153)))))))))))))))))))))))))
def red7203 : Term Key := (.add red4901 (.add red4917 (.add red4927 (.add red4933 (.add red4936 (.add red4937 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4896 (.add red4912 (.add red4922 (.add red4925 (.add red4927 (.add red4928 (.add red4922 (.add red4942 (.add red4945 (.add red4947 (.add red4948 (.add red4925 (.add red4945 red7178)))))))))))))))))))))))))
def red7228 : Term Key := (.add red4880 (.add red4887 (.add red4892 (.add red4896 (.add red4899 (.add red4901 (.add red4902 (.add red4892 (.add red4908 (.add red4912 (.add red4915 (.add red4917 (.add red4918 (.add red4896 (.add red4912 (.add red4922 (.add red4925 (.add red4927 (.add red4928 (.add red4899 (.add red4915 (.add red4925 (.add red4931 (.add red4933 (.add red4934 red7203)))))))))))))))))))))))))
def red7253 : Term Key := (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4974 (.add red4989 (.add red4994 (.add red4995 red7228)))))))))))))))))))))))))
def red7278 : Term Key := (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4965 (.add red4980 (.add red4983 (.add red4984 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 red7253)))))))))))))))))))))))))
def red7303 : Term Key := (.add red4929 (.add red4935 (.add red4938 (.add red4939 (.add red4929 (.add red4949 (.add red4955 (.add red4958 (.add red4959 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4935 red7278)))))))))))))))))))))))))
def red7328 : Term Key := (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4903 (.add red4919 red7303)))))))))))))))))))))))))
def red7353 : Term Key := (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4971 (.add red4986 red7328)))))))))))))))))))))))))
def red7378 : Term Key := (.add red4937 (.add red4938 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4934 (.add red4954 (.add red4964 red7353)))))))))))))))))))))))))
def red7403 : Term Key := (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4965 (.add red4980 (.add red4983 (.add red4984 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4902 (.add red4918 (.add red4928 (.add red4934 red7378)))))))))))))))))))))))))
def red7428 : Term Key := (.add red4962 (.add red4977 (.add red4979 (.add red4980 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4965 (.add red4980 (.add red4983 (.add red4984 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 red7403)))))))))))))))))))))))))
def red7453 : Term Key := (.add red4926 (.add red4946 (.add red4952 (.add red4954 (.add red4955 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 red7428)))))))))))))))))))))))))
def red7478 : Term Key := (.add red4949 (.add red4955 (.add red4958 (.add red4959 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4900 (.add red4916 (.add red4926 (.add red4932 (.add red4934 (.add red4935 red7453)))))))))))))))))))))))))
def red7503 : Term Key := (.add red4954 (.add red4957 (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4903 (.add red4919 (.add red4929 (.add red4935 (.add red4938 (.add red4939 (.add red4929 red7478)))))))))))))))))))))))))
def red7528 : Term Key := (.add red4954 (.add red4955 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4928 (.add red4948 red7503)))))))))))))))))))))))))
def red7553 : Term Key := (.add red4949 (.add red4926 (.add red4946 (.add red4952 (.add red4954 (.add red4955 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4929 (.add red4949 (.add red4955 (.add red4958 (.add red4959 (.add red4900 (.add red4916 (.add red4926 (.add red4932 (.add red4934 (.add red4935 (.add red4926 (.add red4946 (.add red4952 red7528)))))))))))))))))))))))))
def red7578 : Term Key := (.add red4932 (.add red4934 (.add red4935 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4903 (.add red4919 (.add red4929 (.add red4935 (.add red4938 (.add red4939 (.add red4897 (.add red4913 (.add red4923 (.add red4926 (.add red4928 (.add red4929 (.add red4923 (.add red4943 (.add red4946 (.add red4948 red7553)))))))))))))))))))))))))
def red7603 : Term Key := (.add red4988 (.add red4993 (.add red4994 (.add red4881 (.add red4888 (.add red4893 (.add red4897 (.add red4900 (.add red4902 (.add red4903 (.add red4893 (.add red4909 (.add red4913 (.add red4916 (.add red4918 (.add red4919 (.add red4897 (.add red4913 (.add red4923 (.add red4926 (.add red4928 (.add red4929 (.add red4900 (.add red4916 (.add red4926 red7578)))))))))))))))))))))))))
def red7628 : Term Key := (.add red4982 (.add red4986 (.add red4987 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 red7603)))))))))))))))))))))))))
def red7653 : Term Key := (.add red4972 (.add red4973 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 red7628)))))))))))))))))))))))))
def red7678 : Term Key := (.add red4993 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 red7653)))))))))))))))))))))))))
def red7703 : Term Key := (.add red4986 (.add red4970 (.add red4985 (.add red4990 (.add red4991 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 red7678)))))))))))))))))))))))))
def red7728 : Term Key := (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4963 (.add red4978 (.add red4981 (.add red4982 (.add red4966 (.add red4981 (.add red4985 (.add red4986 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4936 (.add red4956 (.add red4966 (.add red4970 (.add red4971 (.add red4966 (.add red4981 (.add red4985 red7703)))))))))))))))))))))))))
def red7753 : Term Key := (.add red4917 (.add red4927 (.add red4933 (.add red4936 (.add red4937 (.add red4927 (.add red4947 (.add red4953 (.add red4956 (.add red4957 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4936 (.add red4956 (.add red4966 (.add red4970 (.add red4971 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 red7728)))))))))))))))))))))))))
def red7778 : Term Key := (.add red4981 (.add red4985 (.add red4986 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4901 red7753)))))))))))))))))))))))))
def red7803 : Term Key := (.add red4961 (.add red4963 (.add red4964 (.add red4961 (.add red4976 (.add red4978 (.add red4979 (.add red4963 (.add red4978 (.add red4981 (.add red4982 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4963 (.add red4978 (.add red4981 (.add red4982 (.add red4966 red7778)))))))))))))))))))))))))
def red7828 : Term Key := (.add red4931 (.add red4933 (.add red4934 (.add red4925 (.add red4945 (.add red4951 (.add red4953 (.add red4954 (.add red4931 (.add red4951 (.add red4961 (.add red4963 (.add red4964 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4931 (.add red4951 red7803)))))))))))))))))))))))))
def red7853 : Term Key := (.add red4937 (.add red4938 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4899 (.add red4915 (.add red4925 red7828)))))))))))))))))))))))))
def red7878 : Term Key := (.add red4937 (.add red4927 (.add red4947 (.add red4953 (.add red4956 (.add red4957 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4936 (.add red4956 (.add red4966 (.add red4970 (.add red4971 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4902 (.add red4918 (.add red4928 (.add red4934 red7853)))))))))))))))))))))))))
def red7903 : Term Key := (.add red4925 (.add red4945 (.add red4951 (.add red4953 (.add red4954 (.add red4931 (.add red4951 (.add red4961 (.add red4963 (.add red4964 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4901 (.add red4917 (.add red4927 (.add red4933 (.add red4936 red7878)))))))))))))))))))))))))
def red7928 : Term Key := (.add red4942 (.add red4945 (.add red4947 (.add red4948 (.add red4925 (.add red4945 (.add red4951 (.add red4953 (.add red4954 (.add red4927 (.add red4947 (.add red4953 (.add red4956 (.add red4957 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4899 (.add red4915 (.add red4925 (.add red4931 (.add red4933 (.add red4934 red7903)))))))))))))))))))))))))
def red7953 : Term Key := (.add red4899 (.add red4915 (.add red4925 (.add red4931 (.add red4933 (.add red4934 (.add red4901 (.add red4917 (.add red4927 (.add red4933 (.add red4936 (.add red4937 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4896 (.add red4912 (.add red4922 (.add red4925 (.add red4927 (.add red4928 (.add red4922 red7928)))))))))))))))))))))))))
def red7978 : Term Key := (.add red4987 (.add red4988 (.add red4969 (.add red4984 (.add red4988 (.add red4989 (.add red4880 (.add red4887 (.add red4892 (.add red4896 (.add red4899 (.add red4901 (.add red4902 (.add red4892 (.add red4908 (.add red4912 (.add red4915 (.add red4917 (.add red4918 (.add red4896 (.add red4912 (.add red4922 (.add red4925 (.add red4927 (.add red4928 red7953)))))))))))))))))))))))))
def red8003 : Term Key := (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4965 (.add red4980 (.add red4983 (.add red4984 (.add red4968 (.add red4983 red7978)))))))))))))))))))))))))
def red8028 : Term Key := (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4962 (.add red4977 (.add red4979 (.add red4980 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4965 (.add red4980 (.add red4983 (.add red4984 (.add red4934 (.add red4954 (.add red4964 red8003)))))))))))))))))))))))))
def red8053 : Term Key := (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4900 (.add red4916 (.add red4926 (.add red4932 (.add red4934 (.add red4935 (.add red4926 (.add red4946 (.add red4952 (.add red4954 (.add red4955 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 red8028)))))))))))))))))))))))))
def red8078 : Term Key := (.add red4963 (.add red4978 (.add red4981 (.add red4982 (.add red4966 (.add red4981 (.add red4985 (.add red4986 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 red8053)))))))))))))))))))))))))
def red8103 : Term Key := (.add red4964 (.add red4967 (.add red4968 (.add red4931 (.add red4951 (.add red4961 (.add red4963 (.add red4964 (.add red4961 (.add red4976 (.add red4978 (.add red4979 (.add red4963 (.add red4978 (.add red4981 (.add red4982 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 red8078)))))))))))))))))))))))))
def red8128 : Term Key := (.add red4983 (.add red4984 (.add red4899 (.add red4915 (.add red4925 (.add red4931 (.add red4933 (.add red4934 (.add red4925 (.add red4945 (.add red4951 (.add red4953 (.add red4954 (.add red4931 (.add red4951 (.add red4961 (.add red4963 (.add red4964 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4934 (.add red4954 red8103)))))))))))))))))))))))))
def red8153 : Term Key := (.add red4978 (.add red4979 (.add red4963 (.add red4978 (.add red4981 (.add red4982 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4962 (.add red4977 (.add red4979 (.add red4980 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4965 (.add red4980 red8128)))))))))))))))))))))))))
def red8176 : Term Key := (.add red4950 (.add red4960 (.add red4961 (.add red4962 (.add red4960 (.add (.mul (.arg (.prob .all .here 3)) red4536) (.add red4976 (.add red4977 (.add red4961 (.add red4976 (.add red4978 (.add red4979 (.add red4962 (.add red4977 (.add red4979 (.add red4980 (.add red4931 (.add red4951 (.add red4961 (.add red4963 (.add red4964 (.add red4961 (.add red4976 red8153)))))))))))))))))))))))
def red8201 : Term Key := (.add red4924 (.add red4930 (.add red4931 (.add red4932 (.add red4924 (.add red4944 (.add red4950 (.add red4951 (.add red4952 (.add red4930 (.add red4950 (.add red4960 (.add red4961 (.add red4962 (.add red4931 (.add red4951 (.add red4961 (.add red4963 (.add red4964 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4930 red8176)))))))))))))))))))))))))
def red8226 : Term Key := (.add red4932 (.add red4934 (.add red4935 (.add red4926 (.add red4946 (.add red4952 (.add red4954 (.add red4955 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4898 (.add red4914 red8201)))))))))))))))))))))))))
def red8251 : Term Key := (.add red4933 (.add red4934 (.add red4925 (.add red4945 (.add red4951 (.add red4953 (.add red4954 (.add red4931 (.add red4951 (.add red4961 (.add red4963 (.add red4964 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4900 (.add red4916 (.add red4926 red8226)))))))))))))))))))))))))
def red8276 : Term Key := (.add red4932 (.add red4924 (.add red4944 (.add red4950 (.add red4951 (.add red4952 (.add red4930 (.add red4950 (.add red4960 (.add red4961 (.add red4962 (.add red4931 (.add red4951 (.add red4961 (.add red4963 (.add red4964 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4899 (.add red4915 (.add red4925 (.add red4931 red8251)))))))))))))))))))))))))
def red8301 : Term Key := (.add red4921 (.add red4941 (.add red4944 (.add red4945 (.add red4946 (.add red4924 (.add red4944 (.add red4950 (.add red4951 (.add red4952 (.add red4925 (.add red4945 (.add red4951 (.add red4953 (.add red4954 (.add red4926 (.add red4946 (.add red4952 (.add red4954 (.add red4955 (.add red4898 (.add red4914 (.add red4924 (.add red4930 (.add red4931 red8276)))))))))))))))))))))))))
def red8326 : Term Key := (.add red4926 (.add red4898 (.add red4914 (.add red4924 (.add red4930 (.add red4931 (.add red4932 (.add red4899 (.add red4915 (.add red4925 (.add red4931 (.add red4933 (.add red4934 (.add red4900 (.add red4916 (.add red4926 (.add red4932 (.add red4934 (.add red4935 (.add red4895 (.add red4911 (.add red4921 (.add red4924 (.add red4925 (.add red4926 red8301)))))))))))))))))))))))))
def red8351 : Term Key := (.add red4972 (.add red4973 (.add red4939 (.add red4959 (.add red4969 (.add red4973 (.add red4974 (.add red4879 (.add red4886 (.add red4891 (.add red4895 (.add red4898 (.add red4899 (.add red4900 (.add red4891 (.add red4907 (.add red4911 (.add red4914 (.add red4915 (.add red4916 (.add red4895 (.add red4911 (.add red4921 (.add red4924 (.add red4925 red8326)))))))))))))))))))))))))
def red8376 : Term Key := (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4903 (.add red4919 (.add red4929 (.add red4935 (.add red4938 (.add red4939 (.add red4929 (.add red4949 (.add red4955 (.add red4958 (.add red4959 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4938 (.add red4958 (.add red4968 red8351)))))))))))))))))))))))))
def red8401 : Term Key := (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 red8376)))))))))))))))))))))))))
def red8426 : Term Key := (.add red4949 (.add red4955 (.add red4958 (.add red4959 (.add red4900 (.add red4916 (.add red4926 (.add red4932 (.add red4934 (.add red4935 (.add red4926 (.add red4946 (.add red4952 (.add red4954 (.add red4955 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 red8401)))))))))))))))))))))))))
def red8451 : Term Key := (.add red4935 (.add red4938 (.add red4939 (.add red4897 (.add red4913 (.add red4923 (.add red4926 (.add red4928 (.add red4929 (.add red4923 (.add red4943 (.add red4946 (.add red4948 (.add red4949 (.add red4926 (.add red4946 (.add red4952 (.add red4954 (.add red4955 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4929 red8426)))))))))))))))))))))))))
def red8476 : Term Key := (.add red4913 (.add red4916 (.add red4918 (.add red4919 (.add red4897 (.add red4913 (.add red4923 (.add red4926 (.add red4928 (.add red4929 (.add red4900 (.add red4916 (.add red4926 (.add red4932 (.add red4934 (.add red4935 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4903 (.add red4919 (.add red4929 red8451)))))))))))))))))))))))))
def red8501 : Term Key := (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4881 (.add red4888 (.add red4893 (.add red4897 (.add red4900 (.add red4902 (.add red4903 (.add red4893 (.add red4909 red8476)))))))))))))))))))))))))
def red8526 : Term Key := (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4936 (.add red4956 (.add red4966 (.add red4970 (.add red4971 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4928 (.add red4948 (.add red4954 (.add red4957 red8501)))))))))))))))))))))))))
def red8551 : Term Key := (.add red4951 (.add red4961 (.add red4963 (.add red4964 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4901 (.add red4917 (.add red4927 (.add red4933 (.add red4936 (.add red4937 (.add red4927 (.add red4947 (.add red4953 (.add red4956 (.add red4957 red8526)))))))))))))))))))))))))
def red8576 : Term Key := (.add red4951 (.add red4953 (.add red4954 (.add red4927 (.add red4947 (.add red4953 (.add red4956 (.add red4957 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4899 (.add red4915 (.add red4925 (.add red4931 (.add red4933 (.add red4934 (.add red4925 (.add red4945 (.add red4951 (.add red4953 (.add red4954 (.add red4931 red8551)))))))))))))))))))))))))
def red8601 : Term Key := (.add red4901 (.add red4917 (.add red4927 (.add red4933 (.add red4936 (.add red4937 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4896 (.add red4912 (.add red4922 (.add red4925 (.add red4927 (.add red4928 (.add red4922 (.add red4942 (.add red4945 (.add red4947 (.add red4948 (.add red4925 (.add red4945 red8576)))))))))))))))))))))))))
def red8626 : Term Key := (.add red4880 (.add red4887 (.add red4892 (.add red4896 (.add red4899 (.add red4901 (.add red4902 (.add red4892 (.add red4908 (.add red4912 (.add red4915 (.add red4917 (.add red4918 (.add red4896 (.add red4912 (.add red4922 (.add red4925 (.add red4927 (.add red4928 (.add red4899 (.add red4915 (.add red4925 (.add red4931 (.add red4933 (.add red4934 red8601)))))))))))))))))))))))))
def red8651 : Term Key := (.add red4916 (.add red4926 (.add red4932 (.add red4934 (.add red4935 (.add red4926 (.add red4946 (.add red4952 (.add red4954 (.add red4955 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4935 (.add red4955 (.add red4965 (.add red4968 (.add red4969 red8626)))))))))))))))))))))))))
def red8676 : Term Key := (.add red4925 (.add red4931 (.add red4933 (.add red4934 (.add red4925 (.add red4945 (.add red4951 (.add red4953 (.add red4954 (.add red4931 (.add red4951 (.add red4961 (.add red4963 (.add red4964 (.add red4933 (.add red4953 (.add red4963 (.add red4966 (.add red4967 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4900 red8651)))))))))))))))))))))))))
def red8701 : Term Key := (.add red4930 (.add red4931 (.add red4932 (.add red4924 (.add red4944 (.add red4950 (.add red4951 (.add red4952 (.add red4930 (.add red4950 (.add red4960 (.add red4961 (.add red4962 (.add red4931 (.add red4951 (.add red4961 (.add red4963 (.add red4964 (.add red4932 (.add red4952 (.add red4962 (.add red4964 (.add red4965 (.add red4899 (.add red4915 red8676)))))))))))))))))))))))))
def red8726 : Term Key := (.add red4925 (.add red4926 (.add red4921 (.add red4941 (.add red4944 (.add red4945 (.add red4946 (.add red4924 (.add red4944 (.add red4950 (.add red4951 (.add red4952 (.add red4925 (.add red4945 (.add red4951 (.add red4953 (.add red4954 (.add red4926 (.add red4946 (.add red4952 (.add red4954 (.add red4955 (.add red4898 (.add red4914 (.add red4924 red8701)))))))))))))))))))))))))
def red8751 : Term Key := (.add red4924 (.add red4925 (.add red4926 (.add red4898 (.add red4914 (.add red4924 (.add red4930 (.add red4931 (.add red4932 (.add red4899 (.add red4915 (.add red4925 (.add red4931 (.add red4933 (.add red4934 (.add red4900 (.add red4916 (.add red4926 (.add red4932 (.add red4934 (.add red4935 (.add red4895 (.add red4911 (.add red4921 (.add red4924 red8726)))))))))))))))))))))))))
def red8776 : Term Key := (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4929 (.add red4949 (.add red4955 (.add red4958 (.add red4959 (.add red4879 (.add red4886 (.add red4891 (.add red4895 (.add red4898 (.add red4899 (.add red4900 (.add red4891 (.add red4907 (.add red4911 (.add red4914 (.add red4915 (.add red4916 (.add red4895 (.add red4911 (.add red4921 red8751)))))))))))))))))))))))))
def red8801 : Term Key := (.add red4953 (.add red4956 (.add red4957 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4897 (.add red4913 (.add red4923 (.add red4926 (.add red4928 (.add red4929 (.add red4923 (.add red4943 (.add red4946 (.add red4948 (.add red4949 (.add red4926 (.add red4946 (.add red4952 (.add red4954 (.add red4955 (.add red4928 red8776)))))))))))))))))))))))))
def red8826 : Term Key := (.add red4953 (.add red4954 (.add red4926 (.add red4946 (.add red4952 (.add red4954 (.add red4955 (.add red4896 (.add red4912 (.add red4922 (.add red4925 (.add red4927 (.add red4928 (.add red4922 (.add red4942 (.add red4945 (.add red4947 (.add red4948 (.add red4925 (.add red4945 (.add red4951 (.add red4953 (.add red4954 (.add red4927 (.add red4947 red8801)))))))))))))))))))))))))
def red8851 : Term Key := (.add red4948 (.add red4923 (.add red4943 (.add red4946 (.add red4948 (.add red4949 (.add red4895 (.add red4911 (.add red4921 (.add red4924 (.add red4925 (.add red4926 (.add red4921 (.add red4941 (.add red4944 (.add red4945 (.add red4946 (.add red4924 (.add red4944 (.add red4950 (.add red4951 (.add red4952 (.add red4925 (.add red4945 (.add red4951 red8826)))))))))))))))))))))))))
def red8874 : Term Key := (.add red4926 (.add red4928 (.add red4929 (.add red4894 (.add red4910 (.add red4920 (.add red4921 (.add red4922 (.add red4923 (.add red4920 (.add (.mul (.arg (.prob .all .here 4)) red4691) (.add red4941 (.add red4942 (.add red4943 (.add red4921 (.add red4941 (.add red4944 (.add red4945 (.add red4946 (.add red4922 (.add red4942 (.add red4945 (.add red4947 red8851)))))))))))))))))))))))
def red8899 : Term Key := (.add red4910 (.add red4911 (.add red4912 (.add red4913 (.add red4894 (.add red4910 (.add red4920 (.add red4921 (.add red4922 (.add red4923 (.add red4895 (.add red4911 (.add red4921 (.add red4924 (.add red4925 (.add red4926 (.add red4896 (.add red4912 (.add red4922 (.add red4925 (.add red4927 (.add red4928 (.add red4897 (.add red4913 (.add red4923 red8874)))))))))))))))))))))))))
def red8924 : Term Key := (.add red4926 (.add red4932 (.add red4934 (.add red4935 (.add red4902 (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4903 (.add red4919 (.add red4929 (.add red4935 (.add red4938 (.add red4939 (.add red4878 (.add red4885 (.add red4890 (.add red4894 (.add red4895 (.add red4896 (.add red4897 (.add red4890 (.add red4906 red8899)))))))))))))))))))))))))
def red8949 : Term Key := (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4881 (.add red4888 (.add red4893 (.add red4897 (.add red4900 (.add red4902 (.add red4903 (.add red4893 (.add red4909 (.add red4913 (.add red4916 (.add red4918 (.add red4919 (.add red4897 (.add red4913 (.add red4923 (.add red4926 (.add red4928 (.add red4929 (.add red4900 (.add red4916 red8924)))))))))))))))))))))))))
def red8974 : Term Key := (.add red4908 (.add red4912 (.add red4915 (.add red4917 (.add red4918 (.add red4896 (.add red4912 (.add red4922 (.add red4925 (.add red4927 (.add red4928 (.add red4899 (.add red4915 (.add red4925 (.add red4931 (.add red4933 (.add red4934 (.add red4901 (.add red4917 (.add red4927 (.add red4933 (.add red4936 (.add red4937 (.add red4902 (.add red4918 red8949)))))))))))))))))))))))))
def red8999 : Term Key := (.add red4914 (.add red4924 (.add red4930 (.add red4931 (.add red4932 (.add red4899 (.add red4915 (.add red4925 (.add red4931 (.add red4933 (.add red4934 (.add red4900 (.add red4916 (.add red4926 (.add red4932 (.add red4934 (.add red4935 (.add red4880 (.add red4887 (.add red4892 (.add red4896 (.add red4899 (.add red4901 (.add red4902 (.add red4892 red8974)))))))))))))))))))))))))
def red9024 : Term Key := (.add red4913 (.add red4923 (.add red4926 (.add red4928 (.add red4929 (.add red4879 (.add red4886 (.add red4891 (.add red4895 (.add red4898 (.add red4899 (.add red4900 (.add red4891 (.add red4907 (.add red4911 (.add red4914 (.add red4915 (.add red4916 (.add red4895 (.add red4911 (.add red4921 (.add red4924 (.add red4925 (.add red4926 (.add red4898 red8999)))))))))))))))))))))))))
def red9049 : Term Key := (.add red4890 (.add red4906 (.add red4910 (.add red4911 (.add red4912 (.add red4913 (.add red4894 (.add red4910 (.add red4920 (.add red4921 (.add red4922 (.add red4923 (.add red4895 (.add red4911 (.add red4921 (.add red4924 (.add red4925 (.add red4926 (.add red4896 (.add red4912 (.add red4922 (.add red4925 (.add red4927 (.add red4928 (.add red4897 red9024)))))))))))))))))))))))))
def red9074 : Term Key := (.add red4891 (.add red4907 (.add red4911 (.add red4914 (.add red4915 (.add red4916 (.add red4892 (.add red4908 (.add red4912 (.add red4915 (.add red4917 (.add red4918 (.add red4893 (.add red4909 (.add red4913 (.add red4916 (.add red4918 (.add red4919 (.add red4878 (.add red4885 (.add red4890 (.add red4894 (.add red4895 (.add red4896 (.add red4897 red9049)))))))))))))))))))))))))
def red9097 : Term Key := (.add red4897 (.add red4900 (.add red4902 (.add red4903 (.add red4877 (.add red4884 (.add red4889 (.add red4890 (.add red4891 (.add red4892 (.add red4893 (.add red4889 (.add (.mul (.arg (.prob .all .here 5)) red4776) (.add red4906 (.add red4907 (.add red4908 (.add red4909 (.add red4890 (.add red4906 (.add red4910 (.add red4911 (.add red4912 (.add red4913 red9074)))))))))))))))))))))))
def red9122 : Term Key := (.add red4893 (.add red4878 (.add red4885 (.add red4890 (.add red4894 (.add red4895 (.add red4896 (.add red4897 (.add red4879 (.add red4886 (.add red4891 (.add red4895 (.add red4898 (.add red4899 (.add red4900 (.add red4880 (.add red4887 (.add red4892 (.add red4896 (.add red4899 (.add red4901 (.add red4902 (.add red4881 (.add red4888 (.add red4893 red9097)))))))))))))))))))))))))
def red9142 : Term Key := (.add (.mul (.arg (.prob .all .here 7)) red4854) (.add red4876 (.add red4877 (.add red4878 (.add red4879 (.add red4880 (.add red4881 (.add red4876 (.add (.mul (.arg (.prob .all .here 6)) red4826) (.add red4884 (.add red4885 (.add red4886 (.add red4887 (.add red4888 (.add red4877 (.add red4884 (.add red4889 (.add red4890 (.add red4891 (.add red4892 red9122))))))))))))))))))))
def red9147 : Term Key := (.mul .one (.mul .one (.atom Dict.k213)))
def entry517 : Entry := ⟨(.moment .d (.raw [1,1,1,1,1,1,1,1])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .here 8)) red4871) red9142)) red9147)),fun _ _ => by code_refl⟩
def red9152 : Term Key := (.mul (.arg (.prob .all .here 6)) red4806)
def red9153 : Term Key := (.mul (.arg (.prob .all .here 6)) red4763)
def red9154 : Term Key := (.mul (.arg (.prob .all .here 6)) red4679)
def red9155 : Term Key := (.mul (.arg (.prob .all .here 6)) red4525)
def red9156 : Term Key := (.mul (.arg (.prob .all .here 6)) red4247)
def red9158 : Term Key := (.mul (.arg (.prob .all .here 5)) red4737)
def red9159 : Term Key := (.mul (.arg (.prob .all .here 5)) red4653)
def red9160 : Term Key := (.mul (.arg (.prob .all .here 5)) red4499)
def red9161 : Term Key := (.mul (.arg (.prob .all .here 5)) red4221)
def red9162 : Term Key := (.mul (.arg (.prob .all .here 5)) red4716)
def red9163 : Term Key := (.mul (.arg (.prob .all .here 5)) red4631)
def red9164 : Term Key := (.mul (.arg (.prob .all .here 5)) red4477)
def red9165 : Term Key := (.mul (.arg (.prob .all .here 5)) red4199)
def red9166 : Term Key := (.mul (.arg (.prob .all .here 5)) red4595)
def red9167 : Term Key := (.mul (.arg (.prob .all .here 5)) red4441)
def red9168 : Term Key := (.mul (.arg (.prob .all .here 5)) red4163)
def red9169 : Term Key := (.mul (.arg (.prob .all .here 5)) red4372)
def red9170 : Term Key := (.mul (.arg (.prob .all .here 5)) red4094)
def red9171 : Term Key := (.mul (.arg (.prob .all .here 5)) red3970)
def red9173 : Term Key := (.mul (.arg (.prob .all .here 4)) red4610)
def red9174 : Term Key := (.mul (.arg (.prob .all .here 4)) red4456)
def red9175 : Term Key := (.mul (.arg (.prob .all .here 4)) red4178)
def red9176 : Term Key := (.mul (.arg (.prob .all .here 4)) red4573)
def red9177 : Term Key := (.mul (.arg (.prob .all .here 4)) red4419)
def red9178 : Term Key := (.mul (.arg (.prob .all .here 4)) red4141)
def red9179 : Term Key := (.mul (.arg (.prob .all .here 4)) red4350)
def red9180 : Term Key := (.mul (.arg (.prob .all .here 4)) red4072)
def red9181 : Term Key := (.mul (.arg (.prob .all .here 4)) red3948)
def red9182 : Term Key := (.mul (.arg (.prob .all .here 4)) red4556)
def red9183 : Term Key := (.mul (.arg (.prob .all .here 4)) red4402)
def red9184 : Term Key := (.mul (.arg (.prob .all .here 4)) red4124)
def red9185 : Term Key := (.mul (.arg (.prob .all .here 4)) red4332)
def red9186 : Term Key := (.mul (.arg (.prob .all .here 4)) red4054)
def red9187 : Term Key := (.mul (.arg (.prob .all .here 4)) red3930)
def red9188 : Term Key := (.mul (.arg (.prob .all .here 4)) red4303)
def red9189 : Term Key := (.mul (.arg (.prob .all .here 4)) red4025)
def red9190 : Term Key := (.mul (.arg (.prob .all .here 4)) red3901)
def red9191 : Term Key := (.mul (.arg (.prob .all .here 4)) red3851)
def red9193 : Term Key := (.mul (.arg (.prob .all .here 3)) red4385)
def red9194 : Term Key := (.mul (.arg (.prob .all .here 3)) red4107)
def red9195 : Term Key := (.mul (.arg (.prob .all .here 3)) red4315)
def red9196 : Term Key := (.mul (.arg (.prob .all .here 3)) red4037)
def red9197 : Term Key := (.mul (.arg (.prob .all .here 3)) red3913)
def red9198 : Term Key := (.mul (.arg (.prob .all .here 3)) red4285)
def red9199 : Term Key := (.mul (.arg (.prob .all .here 3)) red4007)
def red9200 : Term Key := (.mul (.arg (.prob .all .here 3)) red3883)
def red9201 : Term Key := (.mul (.arg (.prob .all .here 3)) red3833)
def red9202 : Term Key := (.mul (.arg (.prob .all .here 3)) red4272)
def red9203 : Term Key := (.mul (.arg (.prob .all .here 3)) red3994)
def red9204 : Term Key := (.mul (.arg (.prob .all .here 3)) red3872)
def red9205 : Term Key := (.mul (.arg (.prob .all .here 3)) red3820)
def red9206 : Term Key := (.mul (.arg (.prob .all .here 3)) red3798)
def red9208 : Term Key := (.mul (.arg (.prob .all .here 2)) red3981)
def red9209 : Term Key := (.mul (.arg (.prob .all .here 2)) red3861)
def red9210 : Term Key := (.mul (.arg (.prob .all .here 2)) red3807)
def red9211 : Term Key := (.mul (.arg (.prob .all .here 2)) red3785)
def red9212 : Term Key := (.mul (.arg (.prob .all .here 2)) red3777)
def red9214 : Term Key := (.add (.mul (.arg (.prob .all .here 1)) red3769) .zero)

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup07

/- Erdos1020General/CodeLookup08.lean -/
section FileCodeLookup08
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red9218 : Term Key := (.add red9206 (.add red9211 (.add red9212 (.add red9212 red9214))))
def red9228 : Term Key := (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9205 (.add red9210 (.add red9211 (.add red9206 (.add red9211 (.add red9212 red9218))))))))))
def red9253 : Term Key := (.add red9205 (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9205 (.add red9210 (.add red9211 (.add red9206 (.add red9211 (.add red9212 red9228)))))))))))))))))))))))))
def red9265 : Term Key := (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9190 (.add red9200 (.add red9204 red9253))))))))))))
def red9290 : Term Key := (.add red9205 (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9205 (.add red9210 (.add red9211 (.add red9206 (.add red9211 (.add red9212 red9265)))))))))))))))))))))))))
def red9315 : Term Key := (.add red9204 (.add red9209 (.add red9210 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9190 (.add red9200 (.add red9204 red9290)))))))))))))))))))))))))
def red9340 : Term Key := (.add red9206 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9203 (.add red9208 (.add red9209 red9315)))))))))))))))))))))))))
def red9365 : Term Key := (.add red9200 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9191 (.add red9201 (.add red9205 red9340)))))))))))))))))))))))))
def red9390 : Term Key := (.add red9168 (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9184 (.add red9194 (.add red9196 (.add red9197 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 red9365)))))))))))))))))))))))))
def red9415 : Term Key := (.add red9161 (.add red9165 (.add red9168 (.add red9170 (.add red9171 (.add red9165 (.add red9175 (.add red9178 (.add red9180 (.add red9181 (.add red9168 (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 red9390)))))))))))))))))))))))))
def red9440 : Term Key := (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9205 (.add red9210 (.add red9211 (.add red9206 (.add red9211 (.add red9212 (.add red9156 red9415)))))))))))))))))))))))))
def red9465 : Term Key := (.add red9209 (.add red9210 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9190 (.add red9200 (.add red9204 (.add red9205 red9440)))))))))))))))))))))))))
def red9490 : Term Key := (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9203 (.add red9208 (.add red9209 (.add red9204 red9465)))))))))))))))))))))))))
def red9515 : Term Key := (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9191 (.add red9201 (.add red9205 (.add red9206 red9490)))))))))))))))))))))))))
def red9540 : Term Key := (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9184 (.add red9194 (.add red9196 (.add red9197 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 red9515)))))))))))))))))))))))))
def red9565 : Term Key := (.add red9165 (.add red9168 (.add red9170 (.add red9171 (.add red9165 (.add red9175 (.add red9178 (.add red9180 (.add red9181 (.add red9168 (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9168 red9540)))))))))))))))))))))))))
def red9590 : Term Key := (.add red9200 (.add red9204 (.add red9205 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9203 (.add red9208 (.add red9209 (.add red9204 (.add red9209 (.add red9210 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 (.add red9156 (.add red9161 red9565)))))))))))))))))))))))))
def red9615 : Term Key := (.add red9209 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9203 (.add red9208 (.add red9209 (.add red9204 (.add red9209 (.add red9210 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 red9590)))))))))))))))))))))))))
def red9638 : Term Key := (.add red9188 (.add red9189 (.add red9185 (.add red9195 (.add red9198 (.add red9199 (.add red9188 (.add red9198 (.add red9202 (.add red9203 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9188 (.add red9198 (.add red9202 (.add red9203 (.add red9202 (.add (.mul (.arg (.prob .all .here 2)) red4259) (.add red9208 (.add red9203 (.add red9208 red9615)))))))))))))))))))))))
def red9663 : Term Key := (.add red9203 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9169 (.add red9179 (.add red9185 red9638)))))))))))))))))))))))))
def red9688 : Term Key := (.add red9186 (.add red9183 (.add red9193 (.add red9195 (.add red9196 (.add red9185 (.add red9195 (.add red9198 (.add red9199 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9169 (.add red9179 (.add red9185 (.add red9188 (.add red9189 (.add red9185 (.add red9195 (.add red9198 (.add red9199 (.add red9188 (.add red9198 (.add red9202 red9663)))))))))))))))))))))))))
def red9713 : Term Key := (.add red9170 (.add red9164 (.add red9174 (.add red9177 (.add red9179 (.add red9180 (.add red9167 (.add red9177 (.add red9183 (.add red9185 (.add red9186 (.add red9169 (.add red9179 (.add red9185 (.add red9188 (.add red9189 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9167 (.add red9177 (.add red9183 (.add red9185 red9688)))))))))))))))))))))))))
def red9738 : Term Key := (.add red9200 (.add red9204 (.add red9205 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9155 (.add red9160 (.add red9164 (.add red9167 (.add red9169 red9713)))))))))))))))))))))))))
def red9763 : Term Key := (.add red9194 (.add red9196 (.add red9197 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 red9738)))))))))))))))))))))))))
def red9788 : Term Key := (.add red9175 (.add red9178 (.add red9180 (.add red9181 (.add red9168 (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9168 (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9184 red9763)))))))))))))))))))))))))
def red9813 : Term Key := (.add red9204 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9156 (.add red9161 (.add red9165 (.add red9168 (.add red9170 (.add red9171 (.add red9165 red9788)))))))))))))))))))))))))
def red9838 : Term Key := (.add red9196 (.add red9185 (.add red9195 (.add red9198 (.add red9199 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9169 (.add red9179 (.add red9185 (.add red9188 (.add red9189 (.add red9185 (.add red9195 (.add red9198 (.add red9199 (.add red9188 (.add red9198 (.add red9202 (.add red9203 (.add red9189 (.add red9199 (.add red9203 red9813)))))))))))))))))))))))))
def red9863 : Term Key := (.add red9179 (.add red9180 (.add red9167 (.add red9177 (.add red9183 (.add red9185 (.add red9186 (.add red9169 (.add red9179 (.add red9185 (.add red9188 (.add red9189 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9167 (.add red9177 (.add red9183 (.add red9185 (.add red9186 (.add red9183 (.add red9193 (.add red9195 red9838)))))))))))))))))))))))))
def red9888 : Term Key := (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9184 (.add red9194 (.add red9196 (.add red9197 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9155 (.add red9160 (.add red9164 (.add red9167 (.add red9169 (.add red9170 (.add red9164 (.add red9174 (.add red9177 red9863)))))))))))))))))))))))))
def red9913 : Term Key := (.add red9193 (.add red9195 (.add red9196 (.add red9184 (.add red9194 (.add red9196 (.add red9197 (.add red9167 (.add red9177 (.add red9183 (.add red9185 (.add red9186 (.add red9183 (.add red9193 (.add red9195 (.add red9196 (.add red9185 (.add red9195 (.add red9198 (.add red9199 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9168 red9888)))))))))))))))))))))))))
def red9936 : Term Key := (.add red9182 (.add red9183 (.add red9184 (.add red9167 (.add red9177 (.add red9183 (.add red9185 (.add red9186 (.add red9168 (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9166 (.add red9176 (.add red9182 (.add red9183 (.add red9184 (.add red9182 (.add (.mul (.arg (.prob .all .here 3)) red4539) (.add red9193 (.add red9194 (.add red9183 red9913)))))))))))))))))))))))
def red9961 : Term Key := (.add red9186 (.add red9187 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9154 (.add red9159 (.add red9163 (.add red9166 (.add red9167 (.add red9168 (.add red9163 (.add red9173 (.add red9176 (.add red9177 (.add red9178 (.add red9166 (.add red9176 red9936)))))))))))))))))))))))))
def red9986 : Term Key := (.add red9186 (.add red9169 (.add red9179 (.add red9185 (.add red9188 (.add red9189 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9156 (.add red9161 (.add red9165 (.add red9168 (.add red9170 (.add red9171 (.add red9165 (.add red9175 (.add red9178 (.add red9180 (.add red9181 (.add red9168 (.add red9178 (.add red9184 red9961)))))))))))))))))))))))))
def red10011 : Term Key := (.add red9167 (.add red9177 (.add red9183 (.add red9185 (.add red9186 (.add red9168 (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9155 (.add red9160 (.add red9164 (.add red9167 (.add red9169 (.add red9170 (.add red9164 (.add red9174 (.add red9177 (.add red9179 (.add red9180 (.add red9167 (.add red9177 (.add red9183 (.add red9185 red9986)))))))))))))))))))))))))
def red10036 : Term Key := (.add red9174 (.add red9177 (.add red9179 (.add red9180 (.add red9165 (.add red9175 (.add red9178 (.add red9180 (.add red9181 (.add red9154 (.add red9159 (.add red9163 (.add red9166 (.add red9167 (.add red9168 (.add red9163 (.add red9173 (.add red9176 (.add red9177 (.add red9178 (.add red9166 (.add red9176 (.add red9182 (.add red9183 (.add red9184 red10011)))))))))))))))))))))))))
def red10059 : Term Key := (.add red9156 (.add red9161 (.add red9165 (.add red9168 (.add red9170 (.add red9171 (.add red9153 (.add red9158 (.add red9162 (.add red9163 (.add red9164 (.add red9165 (.add red9162 (.add (.mul (.arg (.prob .all .here 4)) red4695) (.add red9173 (.add red9174 (.add red9175 (.add red9163 (.add red9173 (.add red9176 (.add red9177 (.add red9178 (.add red9164 red10036)))))))))))))))))))))))
def red10082 : Term Key := (.add (.mul (.arg (.prob .all .here 5)) red4781) (.add red9158 (.add red9159 (.add red9160 (.add red9161 (.add red9153 (.add red9158 (.add red9162 (.add red9163 (.add red9164 (.add red9165 (.add red9154 (.add red9159 (.add red9163 (.add red9166 (.add red9167 (.add red9168 (.add red9155 (.add red9160 (.add red9164 (.add red9167 (.add red9169 (.add red9170 red10059)))))))))))))))))))))))
def red10094 : Term Key := (.mul .one (.mul .one (.atom Dict.k208)))
def entry518 : Entry := ⟨(.moment .d (.raw [1,1,1,1,1,1,1])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .here 7)) red4862) (.add (.mul (.arg (.prob .all .here 6)) red4832) (.add red9152 (.add red9153 (.add red9154 (.add red9155 (.add red9156 (.add red9152 red10082))))))))) red10094)),fun _ _ => by code_refl⟩
def red10100 : Term Key := (.mul .one (.mul .one (.atom Dict.k214)))
def red10102 : Term Key := (.mul .one (.sub (.mul .one red5880) red10100))
def entry519 : Entry := ⟨(.moment .d (.raw [1,1,1,1,1,1,2])),red10102,fun _ _ => by code_refl⟩
def red10105 : Term Key := (.mul (.arg (.prob .all .here 5)) red4750)
def red10106 : Term Key := (.mul (.arg (.prob .all .here 5)) red4666)
def red10107 : Term Key := (.mul (.arg (.prob .all .here 5)) red4512)
def red10108 : Term Key := (.mul (.arg (.prob .all .here 5)) red4234)
def red10110 : Term Key := (.mul (.arg (.prob .all .here 4)) red4620)
def red10111 : Term Key := (.mul (.arg (.prob .all .here 4)) red4466)
def red10112 : Term Key := (.mul (.arg (.prob .all .here 4)) red4188)
def red10113 : Term Key := (.mul (.arg (.prob .all .here 4)) red4584)
def red10114 : Term Key := (.mul (.arg (.prob .all .here 4)) red4430)
def red10115 : Term Key := (.mul (.arg (.prob .all .here 4)) red4152)
def red10116 : Term Key := (.mul (.arg (.prob .all .here 4)) red4361)
def red10117 : Term Key := (.mul (.arg (.prob .all .here 4)) red4083)
def red10118 : Term Key := (.mul (.arg (.prob .all .here 4)) red3959)
def red10120 : Term Key := (.mul (.arg (.prob .all .here 3)) red4393)
def red10121 : Term Key := (.mul (.arg (.prob .all .here 3)) red4115)
def red10122 : Term Key := (.mul (.arg (.prob .all .here 3)) red4323)
def red10123 : Term Key := (.mul (.arg (.prob .all .here 3)) red4045)
def red10124 : Term Key := (.mul (.arg (.prob .all .here 3)) red3921)
def red10125 : Term Key := (.mul (.arg (.prob .all .here 3)) red4294)
def red10126 : Term Key := (.mul (.arg (.prob .all .here 3)) red4016)
def red10127 : Term Key := (.mul (.arg (.prob .all .here 3)) red3892)
def red10128 : Term Key := (.mul (.arg (.prob .all .here 3)) red3842)
def red10130 : Term Key := (.mul (.arg (.prob .all .here 2)) red3987)
def red10131 : Term Key := (.mul (.arg (.prob .all .here 2)) red3813)
def red10132 : Term Key := (.mul (.arg (.prob .all .here 2)) red3791)
def red10136 : Term Key := (.add red10128 (.add red10131 (.add red10132 (.add red10132 red2512))))
def red10146 : Term Key := (.add red10118 (.add red10124 (.add red10127 (.add red10128 (.add red10127 (.add red2510 (.add red10131 (.add red10128 (.add red10131 (.add red10132 red10136))))))))))
def red10170 : Term Key := (.add red10118 (.add red10124 (.add red10127 (.add red10128 (.add red10117 (.add red10123 (.add red10126 (.add red10127 (.add red10126 (.add red10130 (.add red2510 (.add red10127 (.add red2510 (.add red10131 (.add red10118 (.add red10124 (.add red10127 (.add red10128 (.add red10127 (.add red2510 (.add red10131 (.add red10128 (.add red10131 (.add red10132 red10146))))))))))))))))))))))))
def red10183 : Term Key := (.add red10108 (.add red10112 (.add red10115 (.add red10117 (.add red10118 (.add red10115 (.add red10121 (.add red10123 (.add red10124 (.add red10117 (.add red10123 (.add red10126 (.add red10127 red10170)))))))))))))
def red10207 : Term Key := (.add red10118 (.add red10124 (.add red10127 (.add red10128 (.add red10117 (.add red10123 (.add red10126 (.add red10127 (.add red10126 (.add red10130 (.add red2510 (.add red10127 (.add red2510 (.add red10131 (.add red10118 (.add red10124 (.add red10127 (.add red10128 (.add red10127 (.add red2510 (.add red10131 (.add red10128 (.add red10131 (.add red10132 red10183))))))))))))))))))))))))
def red10231 : Term Key := (.add red2510 (.add red10117 (.add red10123 (.add red10126 (.add red10127 (.add red10126 (.add red10130 (.add red2510 (.add red10127 (.add red2510 (.add red10131 (.add red10108 (.add red10112 (.add red10115 (.add red10117 (.add red10118 (.add red10115 (.add red10121 (.add red10123 (.add red10124 (.add red10117 (.add red10123 (.add red10126 (.add red10127 red10207))))))))))))))))))))))))
def red10252 : Term Key := (.add red10114 (.add red10120 (.add red10122 (.add red10123 (.add red10116 (.add red10122 (.add red10125 (.add red10126 (.add red10117 (.add red10123 (.add red10126 (.add red10127 (.add red10116 (.add red10122 (.add red10125 (.add red10126 (.add red10125 (.add (.mul (.arg (.prob .all .here 2)) red4265) (.add red10130 (.add red10126 (.add red10130 red10231)))))))))))))))))))))
def red10275 : Term Key := (.add red10127 (.add red10108 (.add red10112 (.add red10115 (.add red10117 (.add red10118 (.add red10115 (.add red10121 (.add red10123 (.add red10124 (.add red10117 (.add red10123 (.add red10126 (.add red10127 (.add red10118 (.add red10124 (.add red10127 (.add red10128 (.add red10107 (.add red10111 (.add red10114 (.add red10116 (.add red10117 red10252)))))))))))))))))))))))
def red10298 : Term Key := (.add red10120 (.add red10122 (.add red10123 (.add red10115 (.add red10121 (.add red10123 (.add red10124 (.add red10107 (.add red10111 (.add red10114 (.add red10116 (.add red10117 (.add red10114 (.add red10120 (.add red10122 (.add red10123 (.add red10116 (.add red10122 (.add red10125 (.add red10126 (.add red10117 (.add red10123 (.add red10126 red10275)))))))))))))))))))))))
def red10319 : Term Key := (.add red10115 (.add red10107 (.add red10111 (.add red10114 (.add red10116 (.add red10117 (.add red10108 (.add red10112 (.add red10115 (.add red10117 (.add red10118 (.add red10106 (.add red10110 (.add red10113 (.add red10114 (.add red10115 (.add red10113 (.add (.mul (.arg (.prob .all .here 3)) red4547) (.add red10120 (.add red10121 (.add red10114 red10298)))))))))))))))))))))
def red10338 : Term Key := (.mul .one (.mul .one (.atom Dict.k197)))
def red10339 : Term Key := (.sub (.mul .one (.add (.mul (.arg (.prob .all .here 6)) red4847) (.add (.mul (.arg (.prob .all .here 5)) red4793) (.add red10105 (.add red10106 (.add red10107 (.add red10108 (.add red10105 (.add (.mul (.arg (.prob .all .here 4)) red4705) (.add red10110 (.add red10111 (.add red10112 (.add red10106 (.add red10110 (.add red10113 (.add red10114 red10319)))))))))))))))) red10338)
def entry520 : Entry := ⟨(.moment .d (.raw [1,1,1,1,1,1])),(.mul .one red10339),fun _ _ => by code_refl⟩
def red10344 : Term Key := (.mul .one (.mul .one (.atom Dict.k209)))
def red10346 : Term Key := (.mul .one (.sub (.mul .one (.add red9156 red9415)) red10344))
def entry521 : Entry := ⟨(.moment .d (.raw [1,1,1,1,1,2])),red10346,fun _ _ => by code_refl⟩
def red10350 : Term Key := (.mul .one (.mul .one (.atom Dict.k217)))
def red10352 : Term Key := (.mul .one (.sub (.mul .one (.add red4903 red5205)) red10350))
def entry522 : Entry := ⟨(.moment .d (.raw [1,1,1,1,1,3])),red10352,fun _ _ => by code_refl⟩
def red10355 : Term Key := (.mul (.arg (.prob .all .here 4)) red4643)
def red10356 : Term Key := (.mul (.arg (.prob .all .here 4)) red4489)
def red10357 : Term Key := (.mul (.arg (.prob .all .here 4)) red4211)
def red10359 : Term Key := (.mul (.arg (.prob .all .here 3)) red4411)
def red10360 : Term Key := (.mul (.arg (.prob .all .here 3)) red4133)
def red10361 : Term Key := (.mul (.arg (.prob .all .here 3)) red4342)
def red10362 : Term Key := (.mul (.arg (.prob .all .here 3)) red4064)
def red10363 : Term Key := (.mul (.arg (.prob .all .here 3)) red3940)
def red10365 : Term Key := (.mul (.arg (.prob .all .here 2)) red4001)
def red10366 : Term Key := (.mul (.arg (.prob .all .here 2)) red3827)
def red10370 : Term Key := (.add red10363 (.add red2496 (.add red10366 (.add red10366 red2498))))
def red10380 : Term Key := (.add red10357 (.add red10360 (.add red10362 (.add red10363 (.add red10362 (.add red10365 (.add red2496 (.add red10363 (.add red2496 (.add red10366 red10370))))))))))
def red10402 : Term Key := (.add red10362 (.add red10363 (.add red10356 (.add red10359 (.add red10361 (.add red10362 (.add red10361 (.add (.mul (.arg (.prob .all .here 2)) red4279) (.add red10365 (.add red10362 (.add red10365 (.add red2496 (.add red10357 (.add red10360 (.add red10362 (.add red10363 (.add red10362 (.add red10365 (.add red2496 (.add red10363 (.add red2496 (.add red10366 red10380))))))))))))))))))))))
def red10421 : Term Key := (.mul .one (.mul .one (.atom Dict.k196)))
def red10422 : Term Key := (.sub (.mul .one (.add (.mul (.arg (.prob .all .here 5)) red4820) (.add (.mul (.arg (.prob .all .here 4)) red4727) (.add red10355 (.add red10356 (.add red10357 (.add red10355 (.add (.mul (.arg (.prob .all .here 3)) red4565) (.add red10359 (.add red10360 (.add red10356 (.add red10359 (.add red10361 (.add red10362 (.add red10357 (.add red10360 red10402)))))))))))))))) red10421)
def entry523 : Entry := ⟨(.moment .d (.raw [1,1,1,1,1])),(.mul .one red10422),fun _ _ => by code_refl⟩
def red10448 : Term Key := (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 red5055)))))))))))))))))))))))))
def red10473 : Term Key := (.add red4992 (.add red4998 (.add red4999 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 red10448)))))))))))))))))))))))))
def red10498 : Term Key := (.add red4994 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4991 (.add red4997 (.add red4998 red10473)))))))))))))))))))))))))
def red10523 : Term Key := (.add red4987 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 red10498)))))))))))))))))))))))))
def red10548 : Term Key := (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 red10523)))))))))))))))))))))))))
def red10573 : Term Key := (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 red10548)))))))))))))))))))))))))
def red10578 : Term Key := (.mul .one (.mul .one (.atom Dict.k215)))
def red10580 : Term Key := (.mul .one (.sub (.mul .one (.add red4902 red10573)) red10578))
def entry524 : Entry := ⟨(.moment .d (.raw [1,1,1,1,2,2])),red10580,fun _ _ => by code_refl⟩
def red10584 : Term Key := (.mul .one (.mul .one (.atom Dict.k199)))
def red10586 : Term Key := (.mul .one (.sub (.mul .one red10183) red10584))
def entry525 : Entry := ⟨(.moment .d (.raw [1,1,1,1,2])),red10586,fun _ _ => by code_refl⟩
def red10590 : Term Key := (.mul .one (.mul .one (.atom Dict.k210)))
def red10592 : Term Key := (.mul .one (.sub (.mul .one red9265) red10590))
def entry526 : Entry := ⟨(.moment .d (.raw [1,1,1,1,3])),red10592,fun _ _ => by code_refl⟩
def red10596 : Term Key := (.mul .one (.mul .one (.atom Dict.k231)))
def red10598 : Term Key := (.mul .one (.sub (.mul .one red5055) red10596))
def entry527 : Entry := ⟨(.moment .d (.raw [1,1,1,1,4])),red10598,fun _ _ => by code_refl⟩
def red10600 : Term Key := (.mul .one (.mul .one (.atom Dict.k45)))
def entry528 : Entry := ⟨(.moment .d (.raw [1,1,1,1])),(.mul .one (.sub (.mul .one red3202) red10600)),fun _ _ => by code_refl⟩
def red10627 : Term Key := (.add red9204 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9203 (.add red9208 (.add red9209 (.add red9204 (.add red9209 (.add red9210 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 red9228)))))))))))))))))))))))))
def red10643 : Term Key := (.mul .one (.mul .one (.atom Dict.k216)))
def red10645 : Term Key := (.mul .one (.sub (.mul .one (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9189 (.add red9199 (.add red9203 red10627))))))))))))) red10643))
def entry529 : Entry := ⟨(.moment .d (.raw [1,1,1,2,2])),red10645,fun _ _ => by code_refl⟩
def red10649 : Term Key := (.mul .one (.mul .one (.atom Dict.k198)))
def red10651 : Term Key := (.mul .one (.sub (.mul .one red10380) red10649))
def entry530 : Entry := ⟨(.moment .d (.raw [1,1,1,2])),red10651,fun _ _ => by code_refl⟩
def red10655 : Term Key := (.mul .one (.mul .one (.atom Dict.k202)))
def red10657 : Term Key := (.mul .one (.sub (.mul .one red10146) red10655))
def entry531 : Entry := ⟨(.moment .d (.raw [1,1,1,3])),red10657,fun _ _ => by code_refl⟩
def red10661 : Term Key := (.mul .one (.mul .one (.atom Dict.k230)))
def red10663 : Term Key := (.mul .one (.sub (.mul .one red9228) red10661))
def entry532 : Entry := ⟨(.moment .d (.raw [1,1,1,4])),red10663,fun _ _ => by code_refl⟩
def entry533 : Entry := ⟨(.moment .d (.raw [1,1,1])),(.mul .one (.sub (.mul .one red3173) red2307)),fun _ _ => by code_refl⟩
def entry534 : Entry := ⟨(.moment .d (.raw [1,1,2,1,1,1,1])),red10102,fun _ _ => by code_refl⟩
def entry535 : Entry := ⟨(.moment .d (.raw [1,1,2,1,1,1])),red10346,fun _ _ => by code_refl⟩
def entry536 : Entry := ⟨(.moment .d (.raw [1,1,2,1,1,2])),red10580,fun _ _ => by code_refl⟩
def entry537 : Entry := ⟨(.moment .d (.raw [1,1,2,1,1])),red10586,fun _ _ => by code_refl⟩
def entry538 : Entry := ⟨(.moment .d (.raw [1,1,2,1,2])),red10645,fun _ _ => by code_refl⟩
def red10691 : Term Key := (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 red5018)))))))))))))))))))))))))
def red10707 : Term Key := (.mul .one (.mul .one (.atom Dict.k218)))
def red10709 : Term Key := (.mul .one (.sub (.mul .one (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 red10691))))))))))))) red10707))
def entry539 : Entry := ⟨(.moment .d (.raw [1,1,2,1,3])),red10709,fun _ _ => by code_refl⟩
def entry540 : Entry := ⟨(.moment .d (.raw [1,1,2,1])),red10651,fun _ _ => by code_refl⟩
def red10719 : Term Key := (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 red5008))))))))))
def red10744 : Term Key := (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4991 (.add red4997 (.add red4998 (.add red4992 (.add red4998 (.add red4999 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 red10719)))))))))))))))))))))))))
def red10760 : Term Key := (.mul .one (.mul .one (.atom Dict.k221)))
def red10762 : Term Key := (.mul .one (.sub (.mul .one (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 red10744))))))))))))) red10760))
def entry541 : Entry := ⟨(.moment .d (.raw [1,1,2,2,2])),red10762,fun _ _ => by code_refl⟩
def red10776 : Term Key := (.mul .one (.mul .one (.atom Dict.k200)))
def red10778 : Term Key := (.mul .one (.sub (.mul .one (.add red10117 (.add red10123 (.add red10126 (.add red10127 (.add red10126 (.add red10130 (.add red2510 (.add red10127 (.add red2510 (.add red10131 red10136))))))))))) red10776))
def entry542 : Entry := ⟨(.moment .d (.raw [1,1,2,2])),red10778,fun _ _ => by code_refl⟩
def red10792 : Term Key := (.mul .one (.mul .one (.atom Dict.k219)))
def red10794 : Term Key := (.mul .one (.sub (.mul .one (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 red9218))))))))))) red10792))
def entry543 : Entry := ⟨(.moment .d (.raw [1,1,2,3])),red10794,fun _ _ => by code_refl⟩
def red10798 : Term Key := (.mul .one (.mul .one (.atom Dict.k232)))
def red10800 : Term Key := (.mul .one (.sub (.mul .one red10719) red10798))
def entry544 : Entry := ⟨(.moment .d (.raw [1,1,2,4])),red10800,fun _ _ => by code_refl⟩
def red10803 : Term Key := (.mul .one (.sub (.mul .one red3154) red2379))
def entry545 : Entry := ⟨(.moment .d (.raw [1,1,2])),red10803,fun _ _ => by code_refl⟩
def red10806 : Term Key := (.mul .one (.sub (.mul .one red10370) red2429))
def entry546 : Entry := ⟨(.moment .d (.raw [1,1,3])),red10806,fun _ _ => by code_refl⟩
def red10810 : Term Key := (.mul .one (.mul .one (.atom Dict.k229)))
def red10812 : Term Key := (.mul .one (.sub (.mul .one red10136) red10810))
def entry547 : Entry := ⟨(.moment .d (.raw [1,1,4])),red10812,fun _ _ => by code_refl⟩
def entry548 : Entry := ⟨(.moment .d (.raw [1,1])),(.mul .one (.sub (.mul .one red2209) red2353)),fun _ _ => by code_refl⟩
def entry549 : Entry := ⟨(.moment .d (.raw [1,2,1,1,1,1])),red10346,fun _ _ => by code_refl⟩
def entry550 : Entry := ⟨(.moment .d (.raw [1,2,1,1,1])),red10586,fun _ _ => by code_refl⟩
def entry551 : Entry := ⟨(.moment .d (.raw [1,2,1,1,2])),red10645,fun _ _ => by code_refl⟩
def entry552 : Entry := ⟨(.moment .d (.raw [1,2,1,1])),red10651,fun _ _ => by code_refl⟩
def entry553 : Entry := ⟨(.moment .d (.raw [1,2,1,2])),red10778,fun _ _ => by code_refl⟩
def entry554 : Entry := ⟨(.moment .d (.raw [1,2,1,3])),red10794,fun _ _ => by code_refl⟩
def entry555 : Entry := ⟨(.moment .d (.raw [1,2,1])),red10803,fun _ _ => by code_refl⟩
def red10817 : Term Key := (.add red9205 (.add red9210 (.add red9211 (.add red9212 red9214))))
def red10831 : Term Key := (.mul .one (.mul .one (.atom Dict.k222)))
def red10833 : Term Key := (.mul .one (.sub (.mul .one (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9203 (.add red9208 (.add red9209 (.add red9205 (.add red9210 (.add red9211 red10817))))))))))) red10831))
def entry556 : Entry := ⟨(.moment .d (.raw [1,2,2,2])),red10833,fun _ _ => by code_refl⟩
def red10840 : Term Key := (.mul .one (.mul .one (.atom Dict.k201)))
def red10842 : Term Key := (.mul .one (.sub (.mul .one (.add red10362 (.add red10365 (.add red2496 (.add red10366 red2498))))) red10840))
def entry557 : Entry := ⟨(.moment .d (.raw [1,2,2])),red10842,fun _ _ => by code_refl⟩
def red10849 : Term Key := (.mul .one (.mul .one (.atom Dict.k203)))
def red10851 : Term Key := (.mul .one (.sub (.mul .one (.add red10127 (.add red2510 (.add red10131 (.add red10132 red2512))))) red10849))
def entry558 : Entry := ⟨(.moment .d (.raw [1,2,3])),red10851,fun _ _ => by code_refl⟩
def red10855 : Term Key := (.mul .one (.mul .one (.atom Dict.k233)))
def red10857 : Term Key := (.mul .one (.sub (.mul .one red10817) red10855))
def entry559 : Entry := ⟨(.moment .d (.raw [1,2,4])),red10857,fun _ _ => by code_refl⟩
def red10859 : Term Key := (.mul .one (.sub red2226 red2694))
def entry560 : Entry := ⟨(.moment .d (.raw [1,2])),red10859,fun _ _ => by code_refl⟩
def entry561 : Entry := ⟨(.moment .d (.raw [1,3,1,1,1,1])),red10352,fun _ _ => by code_refl⟩
def entry562 : Entry := ⟨(.moment .d (.raw [1,3,1,1,1])),red10592,fun _ _ => by code_refl⟩
def entry563 : Entry := ⟨(.moment .d (.raw [1,3,1,1,2])),red10709,fun _ _ => by code_refl⟩
def entry564 : Entry := ⟨(.moment .d (.raw [1,3,1,1])),red10657,fun _ _ => by code_refl⟩
def entry565 : Entry := ⟨(.moment .d (.raw [1,3,1,2])),red10794,fun _ _ => by code_refl⟩
def red10873 : Term Key := (.mul .one (.mul .one (.atom Dict.k220)))
def entry566 : Entry := ⟨(.moment .d (.raw [1,3,1,3])),(.mul .one (.sub (.mul .one (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 red5008))))))))))) red10873)),fun _ _ => by code_refl⟩
def entry567 : Entry := ⟨(.moment .d (.raw [1,3,1])),red10806,fun _ _ => by code_refl⟩
def red10892 : Term Key := (.mul .one (.mul .one (.atom Dict.k223)))
def red10894 : Term Key := (.mul .one (.sub (.mul .one (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4992 (.add red4998 (.add red4999 (.add red4994 (.add red5000 (.add red5001 (.add red4994 (.add red5000 (.add red5001 (.add red5002 red5004))))))))))))))) red10892))
def entry568 : Entry := ⟨(.moment .d (.raw [1,3,2,2])),red10894,fun _ _ => by code_refl⟩
def entry569 : Entry := ⟨(.moment .d (.raw [1,3,2])),red10851,fun _ _ => by code_refl⟩
def red10901 : Term Key := (.mul .one (.mul .one (.atom Dict.k226)))
def red10903 : Term Key := (.mul .one (.sub (.mul .one (.add red9204 (.add red9209 (.add red9210 (.add red9212 red9214))))) red10901))
def entry570 : Entry := ⟨(.moment .d (.raw [1,3,3])),red10903,fun _ _ => by code_refl⟩
def red10910 : Term Key := (.mul .one (.mul .one (.atom Dict.k234)))
def red10912 : Term Key := (.mul .one (.sub (.mul .one (.add red4993 (.add red4999 (.add red5000 (.add red5002 red5004))))) red10910))
def entry571 : Entry := ⟨(.moment .d (.raw [1,3,4])),red10912,fun _ _ => by code_refl⟩
def red10914 : Term Key := (.mul .one (.sub red2488 red2715))
def entry572 : Entry := ⟨(.moment .d (.raw [1,3])),red10914,fun _ _ => by code_refl⟩
def red10918 : Term Key := (.mul .one (.mul .one (.atom Dict.k228)))
def red10920 : Term Key := (.mul .one (.sub (.mul .one (.add red10366 red2498)) red10918))
def entry573 : Entry := ⟨(.moment .d (.raw [1,4])),red10920,fun _ _ => by code_refl⟩
def entry574 : Entry := ⟨(.moment .d (.raw [1])),(.mul .one (.sub (.mul .one red2212) (.mul .one red2538))),fun _ _ => by code_refl⟩
def entry575 : Entry := ⟨(.moment .d (.raw [2,1,1,1,1])),red10586,fun _ _ => by code_refl⟩
def entry576 : Entry := ⟨(.moment .d (.raw [2,1,1,1])),red10651,fun _ _ => by code_refl⟩
def entry577 : Entry := ⟨(.moment .d (.raw [2,1,1,2])),red10778,fun _ _ => by code_refl⟩
def entry578 : Entry := ⟨(.moment .d (.raw [2,1,1])),red10803,fun _ _ => by code_refl⟩
def entry579 : Entry := ⟨(.moment .d (.raw [2,1,2])),red10842,fun _ _ => by code_refl⟩
def entry580 : Entry := ⟨(.moment .d (.raw [2,1,3])),red10851,fun _ _ => by code_refl⟩
def entry581 : Entry := ⟨(.moment .d (.raw [2,1])),red10859,fun _ _ => by code_refl⟩
def entry582 : Entry := ⟨(.moment .d (.raw [2,2,1,1,1,1])),red10580,fun _ _ => by code_refl⟩
def entry583 : Entry := ⟨(.moment .d (.raw [2,2,1,1,1])),red10645,fun _ _ => by code_refl⟩
def entry584 : Entry := ⟨(.moment .d (.raw [2,2,1,1,2])),red10762,fun _ _ => by code_refl⟩
def entry585 : Entry := ⟨(.moment .d (.raw [2,2,1,1])),red10778,fun _ _ => by code_refl⟩

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup08

/- Erdos1020General/CodeLookup09.lean -/
section FileCodeLookup09
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def entry586 : Entry := ⟨(.moment .d (.raw [2,2,1,2])),red10833,fun _ _ => by code_refl⟩
def entry587 : Entry := ⟨(.moment .d (.raw [2,2,1,3])),red10894,fun _ _ => by code_refl⟩
def entry588 : Entry := ⟨(.moment .d (.raw [2,2,1])),red10842,fun _ _ => by code_refl⟩
def red10926 : Term Key := (.add red4988 (.add red4999 (.add red5001 (.add red5001 red5004))))
def red10940 : Term Key := (.mul .one (.mul .one (.atom Dict.k225)))
def entry589 : Entry := ⟨(.moment .d (.raw [2,2,2,2])),(.mul .one (.sub (.mul .one (.add red4954 (.add red4979 (.add red4986 (.add red4988 (.add red4986 (.add red4997 (.add red4999 (.add red4988 (.add red4999 (.add red5001 red10926))))))))))) red10940)),fun _ _ => by code_refl⟩
def red10950 : Term Key := (.mul .one (.mul .one (.atom Dict.k224)))
def entry590 : Entry := ⟨(.moment .d (.raw [2,2,2])),(.mul .one (.sub (.mul .one (.add red10123 (.add red10130 (.add red10131 (.add red10131 red2512))))) red10950)),fun _ _ => by code_refl⟩
def red10960 : Term Key := (.mul .one (.mul .one (.atom Dict.k227)))
def red10962 : Term Key := (.mul .one (.sub (.mul .one (.add red9200 (.add red9209 (.add red9211 (.add red9211 red9214))))) red10960))
def entry591 : Entry := ⟨(.moment .d (.raw [2,2,3])),red10962,fun _ _ => by code_refl⟩
def red10966 : Term Key := (.mul .one (.mul .one (.atom Dict.k236)))
def red10968 : Term Key := (.mul .one (.sub (.mul .one red10926) red10966))
def entry592 : Entry := ⟨(.moment .d (.raw [2,2,4])),red10968,fun _ _ => by code_refl⟩
def entry593 : Entry := ⟨(.moment .d (.raw [2,2])),(.mul .one (.sub red2240 red2760)),fun _ _ => by code_refl⟩
def red10972 : Term Key := (.mul .one (.sub red2500 red2776))
def entry594 : Entry := ⟨(.moment .d (.raw [2,3])),red10972,fun _ _ => by code_refl⟩
def red10976 : Term Key := (.mul .one (.mul .one (.atom Dict.k235)))
def red10978 : Term Key := (.mul .one (.sub (.mul .one (.add red10131 red2512)) red10976))
def entry595 : Entry := ⟨(.moment .d (.raw [2,4])),red10978,fun _ _ => by code_refl⟩
def entry596 : Entry := ⟨(.moment .d (.raw [2])),(.mul .one (.sub (.mul .one red2208) (.mul .one red2750))),fun _ _ => by code_refl⟩
def entry597 : Entry := ⟨(.moment .d (.raw [3,1,1,1,1])),red10592,fun _ _ => by code_refl⟩
def entry598 : Entry := ⟨(.moment .d (.raw [3,1,1,1])),red10657,fun _ _ => by code_refl⟩
def entry599 : Entry := ⟨(.moment .d (.raw [3,1,1,2])),red10794,fun _ _ => by code_refl⟩
def entry600 : Entry := ⟨(.moment .d (.raw [3,1,1])),red10806,fun _ _ => by code_refl⟩
def entry601 : Entry := ⟨(.moment .d (.raw [3,1,2])),red10851,fun _ _ => by code_refl⟩
def entry602 : Entry := ⟨(.moment .d (.raw [3,1,3])),red10903,fun _ _ => by code_refl⟩
def entry603 : Entry := ⟨(.moment .d (.raw [3,1])),red10914,fun _ _ => by code_refl⟩
def entry604 : Entry := ⟨(.moment .d (.raw [3,2,2])),red10962,fun _ _ => by code_refl⟩
def entry605 : Entry := ⟨(.moment .d (.raw [3,2])),red10972,fun _ _ => by code_refl⟩
def entry606 : Entry := ⟨(.moment .d (.raw [3,3])),(.mul .one (.sub red2514 red2823)),fun _ _ => by code_refl⟩
def red10987 : Term Key := (.mul .one (.mul .one (.atom Dict.k237)))
def red10989 : Term Key := (.mul .one (.sub (.mul .one (.add red9210 red9214)) red10987))
def entry607 : Entry := ⟨(.moment .d (.raw [3,4])),red10989,fun _ _ => by code_refl⟩
def entry608 : Entry := ⟨(.moment .d (.raw [3])),(.mul .one (.sub (.mul .one red2224) (.mul .one red2811))),fun _ _ => by code_refl⟩
def entry609 : Entry := ⟨(.moment .d (.raw [4,1,1,1,1])),red10598,fun _ _ => by code_refl⟩
def entry610 : Entry := ⟨(.moment .d (.raw [4,1,1,1])),red10663,fun _ _ => by code_refl⟩
def entry611 : Entry := ⟨(.moment .d (.raw [4,1,1,2])),red10800,fun _ _ => by code_refl⟩
def entry612 : Entry := ⟨(.moment .d (.raw [4,1,1])),red10812,fun _ _ => by code_refl⟩
def entry613 : Entry := ⟨(.moment .d (.raw [4,1,2])),red10857,fun _ _ => by code_refl⟩
def entry614 : Entry := ⟨(.moment .d (.raw [4,1,3])),red10912,fun _ _ => by code_refl⟩
def entry615 : Entry := ⟨(.moment .d (.raw [4,1])),red10920,fun _ _ => by code_refl⟩
def entry616 : Entry := ⟨(.moment .d (.raw [4,2,2])),red10968,fun _ _ => by code_refl⟩
def entry617 : Entry := ⟨(.moment .d (.raw [4,2])),red10978,fun _ _ => by code_refl⟩
def entry618 : Entry := ⟨(.moment .d (.raw [4,3])),red10989,fun _ _ => by code_refl⟩
def red10996 : Term Key := (.mul .one (.mul .one (.atom Dict.k238)))
def entry619 : Entry := ⟨(.moment .d (.raw [4,4])),(.mul .one (.sub (.mul .one (.add red4999 red5004)) red10996)),fun _ _ => by code_refl⟩
def entry620 : Entry := ⟨(.moment .d (.raw [4])),(.mul .one (.sub (.mul .one red2238) (.mul .one red3422))),fun _ _ => by code_refl⟩
def entry621 : Entry := ⟨(.moment .d (.raw [])),(.mul .one (.sub (.mul .one red3048) (.mul .one red2546))),fun _ _ => by code_refl⟩
def red11008 : Term Key := (.mul .one (.mul .one (.atom Dict.k9)))
def entry622 : Entry := ⟨Dict.k9,(.mul .one red11008),fun _ _ => by code_refl⟩
def red11012 : Term Key := (.mul .one (.mul .one (.atom Dict.k12)))
def entry623 : Entry := ⟨Dict.k12,(.mul .one red11012),fun _ _ => by code_refl⟩
def entry624 : Entry := ⟨(.moment .d (.square .U .J)),(.mul .one red11012),fun _ _ => by code_refl⟩
def red11016 : Term Key := (.mul .one (.mul .one (.atom Dict.k15)))
def entry625 : Entry := ⟨Dict.k15,(.mul .one red11016),fun _ _ => by code_refl⟩
def entry626 : Entry := ⟨Dict.k212,(.mul .one red3252),fun _ _ => by code_refl⟩
def entry627 : Entry := ⟨Dict.k206,(.mul .one red3280),fun _ _ => by code_refl⟩
def entry628 : Entry := ⟨Dict.k243,(.mul .one red3290),fun _ _ => by code_refl⟩
def entry629 : Entry := ⟨Dict.k122,(.mul .one red3308),fun _ _ => by code_refl⟩
def entry630 : Entry := ⟨Dict.k207,(.mul .one red3318),fun _ _ => by code_refl⟩
def entry631 : Entry := ⟨Dict.k244,(.mul .one red3328),fun _ _ => by code_refl⟩
def entry632 : Entry := ⟨Dict.k90,(.mul .one red3342),fun _ _ => by code_refl⟩
def entry633 : Entry := ⟨Dict.k245,(.mul .one red3354),fun _ _ => by code_refl⟩
def entry634 : Entry := ⟨Dict.k97,(.mul .one red3364),fun _ _ => by code_refl⟩
def entry635 : Entry := ⟨Dict.k105,(.mul .one red3374),fun _ _ => by code_refl⟩
def entry636 : Entry := ⟨Dict.k246,(.mul .one red3384),fun _ _ => by code_refl⟩
def entry637 : Entry := ⟨(.moment .g (.field .J [])),(.mul .one red3411),fun _ _ => by code_refl⟩
def entry638 : Entry := ⟨Dict.k211,(.mul .one red3609),fun _ _ => by code_refl⟩
def entry639 : Entry := ⟨Dict.k204,(.mul .one red3630),fun _ _ => by code_refl⟩
def entry640 : Entry := ⟨Dict.k239,(.mul .one red3642),fun _ _ => by code_refl⟩
def entry641 : Entry := ⟨Dict.k120,(.mul .one red3658),fun _ _ => by code_refl⟩
def entry642 : Entry := ⟨Dict.k205,(.mul .one red3670),fun _ _ => by code_refl⟩
def entry643 : Entry := ⟨Dict.k240,(.mul .one red3682),fun _ _ => by code_refl⟩
def entry644 : Entry := ⟨Dict.k88,(.mul .one red3696),fun _ _ => by code_refl⟩
def entry645 : Entry := ⟨Dict.k241,(.mul .one red3709),fun _ _ => by code_refl⟩
def entry646 : Entry := ⟨Dict.k95,(.mul .one red3721),fun _ _ => by code_refl⟩
def entry647 : Entry := ⟨Dict.k103,(.mul .one red3733),fun _ _ => by code_refl⟩
def entry648 : Entry := ⟨Dict.k242,(.mul .one red3745),fun _ _ => by code_refl⟩
def entry649 : Entry := ⟨Dict.k4,(.mul .one red3759),fun _ _ => by code_refl⟩
def entry650 : Entry := ⟨Dict.k213,(.mul .one red9147),fun _ _ => by code_refl⟩
def entry651 : Entry := ⟨Dict.k208,(.mul .one red10094),fun _ _ => by code_refl⟩
def entry652 : Entry := ⟨Dict.k214,(.mul .one red10100),fun _ _ => by code_refl⟩
def entry653 : Entry := ⟨Dict.k197,(.mul .one red10338),fun _ _ => by code_refl⟩
def entry654 : Entry := ⟨Dict.k209,(.mul .one red10344),fun _ _ => by code_refl⟩
def entry655 : Entry := ⟨Dict.k217,(.mul .one red10350),fun _ _ => by code_refl⟩
def entry656 : Entry := ⟨Dict.k196,(.mul .one red10421),fun _ _ => by code_refl⟩
def entry657 : Entry := ⟨Dict.k215,(.mul .one red10578),fun _ _ => by code_refl⟩
def entry658 : Entry := ⟨Dict.k199,(.mul .one red10584),fun _ _ => by code_refl⟩
def entry659 : Entry := ⟨Dict.k210,(.mul .one red10590),fun _ _ => by code_refl⟩
def entry660 : Entry := ⟨Dict.k231,(.mul .one red10596),fun _ _ => by code_refl⟩
def entry661 : Entry := ⟨Dict.k45,(.mul .one red10600),fun _ _ => by code_refl⟩
def entry662 : Entry := ⟨Dict.k216,(.mul .one red10643),fun _ _ => by code_refl⟩
def entry663 : Entry := ⟨Dict.k218,(.mul .one red10707),fun _ _ => by code_refl⟩
def entry664 : Entry := ⟨Dict.k198,(.mul .one red10649),fun _ _ => by code_refl⟩
def entry665 : Entry := ⟨Dict.k202,(.mul .one red10655),fun _ _ => by code_refl⟩
def entry666 : Entry := ⟨Dict.k230,(.mul .one red10661),fun _ _ => by code_refl⟩
def entry667 : Entry := ⟨Dict.k41,(.mul .one red2307),fun _ _ => by code_refl⟩
def entry668 : Entry := ⟨Dict.k221,(.mul .one red10760),fun _ _ => by code_refl⟩
def entry669 : Entry := ⟨Dict.k200,(.mul .one red10776),fun _ _ => by code_refl⟩
def entry670 : Entry := ⟨Dict.k219,(.mul .one red10792),fun _ _ => by code_refl⟩
def entry671 : Entry := ⟨Dict.k232,(.mul .one red10798),fun _ _ => by code_refl⟩
def entry672 : Entry := ⟨Dict.k42,(.mul .one red2379),fun _ _ => by code_refl⟩
def entry673 : Entry := ⟨Dict.k220,(.mul .one red10873),fun _ _ => by code_refl⟩
def entry674 : Entry := ⟨Dict.k43,(.mul .one red2429),fun _ _ => by code_refl⟩
def entry675 : Entry := ⟨Dict.k229,(.mul .one red10810),fun _ _ => by code_refl⟩
def entry676 : Entry := ⟨Dict.k29,(.mul .one red2353),fun _ _ => by code_refl⟩
def entry677 : Entry := ⟨Dict.k222,(.mul .one red10831),fun _ _ => by code_refl⟩
def entry678 : Entry := ⟨Dict.k223,(.mul .one red10892),fun _ _ => by code_refl⟩
def entry679 : Entry := ⟨Dict.k201,(.mul .one red10840),fun _ _ => by code_refl⟩
def entry680 : Entry := ⟨Dict.k203,(.mul .one red10849),fun _ _ => by code_refl⟩
def entry681 : Entry := ⟨Dict.k233,(.mul .one red10855),fun _ _ => by code_refl⟩
def entry682 : Entry := ⟨Dict.k30,(.mul .one red2694),fun _ _ => by code_refl⟩
def entry683 : Entry := ⟨Dict.k226,(.mul .one red10901),fun _ _ => by code_refl⟩
def entry684 : Entry := ⟨Dict.k234,(.mul .one red10910),fun _ _ => by code_refl⟩
def entry685 : Entry := ⟨Dict.k31,(.mul .one red2715),fun _ _ => by code_refl⟩
def entry686 : Entry := ⟨Dict.k228,(.mul .one red10918),fun _ _ => by code_refl⟩
def entry687 : Entry := ⟨Dict.k225,(.mul .one red10940),fun _ _ => by code_refl⟩
def entry688 : Entry := ⟨Dict.k224,(.mul .one red10950),fun _ _ => by code_refl⟩
def entry689 : Entry := ⟨Dict.k227,(.mul .one red10960),fun _ _ => by code_refl⟩
def entry690 : Entry := ⟨Dict.k236,(.mul .one red10966),fun _ _ => by code_refl⟩
def entry691 : Entry := ⟨Dict.k33,(.mul .one red2760),fun _ _ => by code_refl⟩
def entry692 : Entry := ⟨Dict.k35,(.mul .one red2776),fun _ _ => by code_refl⟩
def entry693 : Entry := ⟨Dict.k235,(.mul .one red10976),fun _ _ => by code_refl⟩
def entry694 : Entry := ⟨Dict.k38,(.mul .one red2823),fun _ _ => by code_refl⟩
def entry695 : Entry := ⟨Dict.k237,(.mul .one red10987),fun _ _ => by code_refl⟩
def entry696 : Entry := ⟨Dict.k238,(.mul .one red10996),fun _ _ => by code_refl⟩
def entry697 : Entry := ⟨(.moment .g (.raw [])),(.mul .one (.mul .one red2546)),fun _ _ => by code_refl⟩
def red11092 : Term Key := (.mul .one (.mul .one (.atom Dict.k254)))
def entry698 : Entry := ⟨Dict.k254,(.mul .one red11092),fun _ _ => by code_refl⟩
def red11096 : Term Key := (.mul .one (.mul .one (.atom Dict.k250)))
def entry699 : Entry := ⟨Dict.k250,(.mul .one red11096),fun _ _ => by code_refl⟩
def red11100 : Term Key := (.mul .one (.mul .one (.atom Dict.k259)))
def entry700 : Entry := ⟨Dict.k259,(.mul .one red11100),fun _ _ => by code_refl⟩
def red11104 : Term Key := (.mul .one (.mul .one (.atom Dict.k85)))
def entry701 : Entry := ⟨Dict.k85,(.mul .one red11104),fun _ _ => by code_refl⟩
def red11108 : Term Key := (.mul .one (.mul .one (.atom Dict.k251)))
def entry702 : Entry := ⟨Dict.k251,(.mul .one red11108),fun _ _ => by code_refl⟩
def red11112 : Term Key := (.mul .one (.mul .one (.atom Dict.k260)))
def entry703 : Entry := ⟨Dict.k260,(.mul .one red11112),fun _ _ => by code_refl⟩
def red11116 : Term Key := (.mul .one (.mul .one (.atom Dict.k82)))
def entry704 : Entry := ⟨Dict.k82,(.mul .one red11116),fun _ _ => by code_refl⟩
def entry705 : Entry := ⟨(.moment .h (.field .J [2,1,1])),(.mul .one red11100),fun _ _ => by code_refl⟩
def entry706 : Entry := ⟨(.moment .h (.field .J [2,1])),(.mul .one red11108),fun _ _ => by code_refl⟩
def red11120 : Term Key := (.mul .one (.mul .one (.atom Dict.k261)))
def entry707 : Entry := ⟨Dict.k261,(.mul .one red11120),fun _ _ => by code_refl⟩
def red11124 : Term Key := (.mul .one (.mul .one (.atom Dict.k113)))
def entry708 : Entry := ⟨Dict.k113,(.mul .one red11124),fun _ _ => by code_refl⟩
def red11128 : Term Key := (.mul .one (.mul .one (.atom Dict.k252)))
def entry709 : Entry := ⟨Dict.k252,(.mul .one red11128),fun _ _ => by code_refl⟩
def red11132 : Term Key := (.mul .one (.mul .one (.atom Dict.k262)))
def entry710 : Entry := ⟨Dict.k262,(.mul .one red11132),fun _ _ => by code_refl⟩
def red11134 : Term Key := (.mul .one (.mul .one (.atom Dict.k6)))
def entry711 : Entry := ⟨(.moment .h (.field .J [])),(.mul .one red11134),fun _ _ => by code_refl⟩
def red11138 : Term Key := (.mul .one (.mul .one (.atom Dict.k253)))
def entry712 : Entry := ⟨Dict.k253,(.mul .one red11138),fun _ _ => by code_refl⟩
def red11142 : Term Key := (.mul .one (.mul .one (.atom Dict.k247)))
def entry713 : Entry := ⟨Dict.k247,(.mul .one red11142),fun _ _ => by code_refl⟩
def red11146 : Term Key := (.mul .one (.mul .one (.atom Dict.k255)))
def entry714 : Entry := ⟨Dict.k255,(.mul .one red11146),fun _ _ => by code_refl⟩
def red11150 : Term Key := (.mul .one (.mul .one (.atom Dict.k84)))
def entry715 : Entry := ⟨Dict.k84,(.mul .one red11150),fun _ _ => by code_refl⟩
def red11154 : Term Key := (.mul .one (.mul .one (.atom Dict.k248)))
def entry716 : Entry := ⟨Dict.k248,(.mul .one red11154),fun _ _ => by code_refl⟩
def red11158 : Term Key := (.mul .one (.mul .one (.atom Dict.k256)))
def entry717 : Entry := ⟨Dict.k256,(.mul .one red11158),fun _ _ => by code_refl⟩
def red11162 : Term Key := (.mul .one (.mul .one (.atom Dict.k81)))
def entry718 : Entry := ⟨Dict.k81,(.mul .one red11162),fun _ _ => by code_refl⟩
def entry719 : Entry := ⟨(.moment .h (.field .U [2,1,1])),(.mul .one red11146),fun _ _ => by code_refl⟩
def entry720 : Entry := ⟨(.moment .h (.field .U [2,1])),(.mul .one red11154),fun _ _ => by code_refl⟩
def red11166 : Term Key := (.mul .one (.mul .one (.atom Dict.k257)))
def entry721 : Entry := ⟨Dict.k257,(.mul .one red11166),fun _ _ => by code_refl⟩
def red11170 : Term Key := (.mul .one (.mul .one (.atom Dict.k112)))
def entry722 : Entry := ⟨Dict.k112,(.mul .one red11170),fun _ _ => by code_refl⟩
def red11174 : Term Key := (.mul .one (.mul .one (.atom Dict.k249)))
def entry723 : Entry := ⟨Dict.k249,(.mul .one red11174),fun _ _ => by code_refl⟩
def red11178 : Term Key := (.mul .one (.mul .one (.atom Dict.k258)))
def entry724 : Entry := ⟨Dict.k258,(.mul .one red11178),fun _ _ => by code_refl⟩
def red11180 : Term Key := (.mul .one (.mul .one (.atom Dict.k5)))
def entry725 : Entry := ⟨(.moment .h (.field .U [])),(.mul .one red11180),fun _ _ => by code_refl⟩
def red11182 : Term Key := (.mul .one (.mul .one (.atom Dict.k28)))
def entry726 : Entry := ⟨(.moment .h (.raw [0,1,1,1,1])),(.mul (.mul (.arg (.rank .prev)) .one) red11182),fun _ _ => by code_refl⟩
def entry727 : Entry := ⟨(.moment .h (.raw [0,1,1,1])),(.mul (.mul (.arg (.rank .prev)) .one) red2644),fun _ _ => by code_refl⟩
def red11185 : Term Key := (.mul (.mul (.arg (.rank .prev)) .one) red2658)
def entry728 : Entry := ⟨(.moment .h (.raw [0,1,1,2])),red11185,fun _ _ => by code_refl⟩
def entry729 : Entry := ⟨(.moment .h (.raw [0,1,1,3])),(.mul (.mul (.arg (.rank .prev)) .one) red2672),fun _ _ => by code_refl⟩
def entry730 : Entry := ⟨(.moment .h (.raw [0,1,1])),(.mul (.mul (.arg (.rank .prev)) .one) red2605),fun _ _ => by code_refl⟩
def red11188 : Term Key := (.mul (.mul (.arg (.rank .prev)) .one) red2248)
def entry731 : Entry := ⟨(.moment .h (.raw [0,1,2])),red11188,fun _ _ => by code_refl⟩
def entry732 : Entry := ⟨(.moment .h (.raw [0,1,3])),(.mul (.mul (.arg (.rank .prev)) .one) red2627),fun _ _ => by code_refl⟩
def entry733 : Entry := ⟨(.moment .h (.raw [0,1])),(.mul (.mul (.arg (.rank .prev)) .one) red2562),fun _ _ => by code_refl⟩
def entry734 : Entry := ⟨(.moment .h (.raw [0,2,1,1])),red11185,fun _ _ => by code_refl⟩
def entry735 : Entry := ⟨(.moment .h (.raw [0,2,1])),red11188,fun _ _ => by code_refl⟩
def entry736 : Entry := ⟨(.moment .h (.raw [0,2,2])),(.mul (.mul (.arg (.rank .prev)) .one) red2265),fun _ _ => by code_refl⟩
def entry737 : Entry := ⟨(.moment .h (.raw [0,2,3])),(.mul (.mul (.arg (.rank .prev)) .one) red2282),fun _ _ => by code_refl⟩
def entry738 : Entry := ⟨(.moment .h (.raw [0,2])),(.mul (.mul (.arg (.rank .prev)) .one) red2245),fun _ _ => by code_refl⟩
def entry739 : Entry := ⟨(.moment .h (.raw [0,3])),(.mul (.mul (.arg (.rank .prev)) .one) red2589),fun _ _ => by code_refl⟩
def entry740 : Entry := ⟨(.moment .h (.raw [0])),(.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.mul .one red2310))),fun _ _ => by code_refl⟩
def red11198 : Term Key := (.mul .one (.mul .one (.atom Dict.k163)))
def entry741 : Entry := ⟨Dict.k163,(.mul .one red11198),fun _ _ => by code_refl⟩
def red11202 : Term Key := (.mul .one (.mul .one (.atom Dict.k147)))
def entry742 : Entry := ⟨Dict.k147,(.mul .one red11202),fun _ _ => by code_refl⟩
def red11206 : Term Key := (.mul .one (.mul .one (.atom Dict.k171)))
def entry743 : Entry := ⟨Dict.k171,(.mul .one red11206),fun _ _ => by code_refl⟩
def red11210 : Term Key := (.mul .one (.mul .one (.atom Dict.k133)))
def entry744 : Entry := ⟨Dict.k133,(.mul .one red11210),fun _ _ => by code_refl⟩
def red11214 : Term Key := (.mul .one (.mul .one (.atom Dict.k154)))
def entry745 : Entry := ⟨Dict.k154,(.mul .one red11214),fun _ _ => by code_refl⟩
def red11218 : Term Key := (.mul .one (.mul .one (.atom Dict.k170)))
def entry746 : Entry := ⟨Dict.k170,(.mul .one red11218),fun _ _ => by code_refl⟩
def red11222 : Term Key := (.mul .one (.mul .one (.atom Dict.k131)))
def entry747 : Entry := ⟨Dict.k131,(.mul .one red11222),fun _ _ => by code_refl⟩
def red11226 : Term Key := (.mul .one (.mul .one (.atom Dict.k176)))
def entry748 : Entry := ⟨Dict.k176,(.mul .one red11226),fun _ _ => by code_refl⟩
def red11230 : Term Key := (.mul .one (.mul .one (.atom Dict.k137)))
def entry749 : Entry := ⟨Dict.k137,(.mul .one red11230),fun _ _ => by code_refl⟩
def red11234 : Term Key := (.mul .one (.mul .one (.atom Dict.k153)))
def entry750 : Entry := ⟨Dict.k153,(.mul .one red11234),fun _ _ => by code_refl⟩
def red11238 : Term Key := (.mul .one (.mul .one (.atom Dict.k169)))
def entry751 : Entry := ⟨Dict.k169,(.mul .one red11238),fun _ _ => by code_refl⟩
def entry752 : Entry := ⟨Dict.k28,(.mul .one red11182),fun _ _ => by code_refl⟩
def red11243 : Term Key := (.mul .one (.mul .one (.atom Dict.k158)))
def entry753 : Entry := ⟨Dict.k158,(.mul .one red11243),fun _ _ => by code_refl⟩
def red11247 : Term Key := (.mul .one (.mul .one (.atom Dict.k175)))
def entry754 : Entry := ⟨Dict.k175,(.mul .one red11247),fun _ _ => by code_refl⟩

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup09
