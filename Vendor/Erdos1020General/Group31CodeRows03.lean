module

public import Vendor.Erdos1020General.Group30CodeLookup14

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/CodeRows03.lean -/
section FileCodeRows03
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr2339 : Term Entry := (.mul (.atom entry1341) (.atom entry1341))
def expr2340 : Term Entry := (.mul expr2339 (.atom entry1286))
def expr2381 : Term Entry := (.mul (.atom entry1342) (.atom entry416))
def expr2383 : Term Entry := (.mul (.atom entry416) (.atom entry1342))
def expr2387 : Term Entry := (.mul (.atom entry1342) (.atom entry1358))
def expr2389 : Term Entry := (.mul (.atom entry1358) (.atom entry1342))
def baseBlocks376 : List (Term Entry) := [
  (.div (.add (.mul expr2299 (.atom entry1239)) (.mul expr2301 (.atom entry1239))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry1239)) (.mul expr2307 (.atom entry1239))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry1261)) (.mul expr2301 (.atom entry1261))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry1261)) (.mul expr2307 (.atom entry1261))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry1213)) (.mul expr2301 (.atom entry1213))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry1213)) (.mul expr2307 (.atom entry1213))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1193)) (.mul (.mul .one (.atom entry1341)) (.atom entry1193))) (.nat 2)), (.div (.add expr2340 expr2340) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1286)) (.mul (.mul .one (.atom entry1342)) (.atom entry1286))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1239)) (.mul (.mul .one (.atom entry1342)) (.atom entry1239))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1213)) (.mul (.mul .one (.atom entry1342)) (.atom entry1213))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1198)) (.mul (.mul .one (.atom entry1342)) (.atom entry1198))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1225)) (.mul (.mul .one (.atom entry1342)) (.atom entry1225))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1261)) (.mul (.mul .one (.atom entry1342)) (.atom entry1261))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1273)) (.mul (.mul .one (.atom entry1342)) (.atom entry1273))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1181)) (.mul (.mul .one (.atom entry1342)) (.atom entry1181))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1167)) (.mul (.mul .one (.atom entry1342)) (.atom entry1167))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry1286)) (.mul expr2383 (.atom entry1286))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry1286)) (.mul expr2389 (.atom entry1286))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry1239)) (.mul expr2383 (.atom entry1239))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry1239)) (.mul expr2389 (.atom entry1239))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry1261)) (.mul expr2383 (.atom entry1261))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry1261)) (.mul expr2389 (.atom entry1261))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry1213)) (.mul expr2383 (.atom entry1213))) (.nat 2))]
def expr2421 : Term Entry := (.mul (.atom entry1342) (.atom entry1341))
def expr2423 : Term Entry := (.mul (.atom entry1341) (.atom entry1342))
def expr2427 : Term Entry := (.mul (.atom entry1342) (.atom entry1342))
def expr2428 : Term Entry := (.mul expr2427 (.atom entry1286))
def baseBlocks400 : List (Term Entry) := [
  (.div (.add (.mul expr2387 (.atom entry1213)) (.mul expr2389 (.atom entry1213))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1193)) (.mul (.mul .one (.atom entry1342)) (.atom entry1193))) (.nat 2)),
  (.div (.add (.mul expr2421 (.atom entry1286)) (.mul expr2423 (.atom entry1286))) (.nat 2)), (.div (.add expr2428 expr2428) (.nat 2)),
  expr1703, expr1706,
  expr1709, expr1709,
  expr1712, expr1715,
  expr1712, expr1715,
  expr1719, expr1723,
  expr1715, expr1719,
  expr1723, expr2208,
  expr2260, (.div (.add expr1729 expr1729) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1205)) expr1735) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1202)) expr1741) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1200)) expr2210) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1199)) (.mul (.mul .one .one) (.atom entry1184))) (.nat 2))]
def expr2452 : Term Entry := (.mul (.mul .one .one) (.atom entry1201))
def expr2496 : Term Entry := (.mul (.mul .one .one) (.atom entry1231))
def expr2504 : Term Entry := (.mul (.mul .one .one) (.atom entry1207))
def baseBlocks424 : List (Term Entry) := [
  (.div (.add expr2452 expr2452) (.nat 2)), expr1726,
  expr1731, expr1737,
  expr1743, (.div (.add expr2212 expr2210) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1216)) (.mul (.mul .one .one) (.atom entry1203))) (.nat 2)), expr1747,
  (.div (.add expr1774 expr1774) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1232)) expr1778) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1229)) expr1784) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1227)) expr2220) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1226)) (.mul (.mul .one .one) (.atom entry1187))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1228)) (.mul (.mul .one .one) (.atom entry1204))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1230)) (.mul (.mul .one .one) (.atom entry1219))) (.nat 2)), (.div (.add expr2496 expr2496) (.nat 2)),
  expr1750, expr1753,
  expr1756, expr1760,
  (.div (.add expr2216 expr1741) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1242)) expr2504) (.nat 2)),
  expr1766, (.div (.add (.mul (.mul .one .one) (.atom entry1245)) (.mul (.mul .one .one) (.atom entry1234))) (.nat 2))]
def expr2552 : Term Entry := (.mul (.mul .one .one) (.atom entry1255))
def expr2556 : Term Entry := (.mul (.mul .one .one) (.atom entry1254))
def expr2580 : Term Entry := (.mul (.mul .one .one) (.atom entry1285))
def baseBlocks448 : List (Term Entry) := [
  expr1769, expr1769,
  (.div (.add (.mul (.mul .one .one) (.atom entry1253)) expr1764) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1250)) expr2504) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1248)) (.mul (.mul .one .one) (.atom entry1194))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1247)) (.mul (.mul .one .one) (.atom entry1189))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1249)) (.mul (.mul .one .one) (.atom entry1206))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1251)) (.mul (.mul .one .one) (.atom entry1221))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1252)) (.mul (.mul .one .one) (.atom entry1233))) (.nat 2)), (.div (.add expr2552 expr2552) (.nat 2)),
  (.div (.add expr2556 expr2556) (.nat 2)), expr1772,
  expr1776, expr1780,
  expr1786, (.div (.add expr2222 expr2220) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1264)) (.mul (.mul .one .one) (.atom entry1208))) (.nat 2)), expr1792,
  (.div (.add (.mul (.mul .one .one) (.atom entry1267)) (.mul (.mul .one .one) (.atom entry1235))) (.nat 2)), expr1796,
  (.div (.add (.mul (.mul .one .one) (.atom entry1269)) (.mul (.mul .one .one) (.atom entry1256))) (.nat 2)), expr1799,
  (.div (.add expr2580 expr2580) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1280)) (.mul (.mul .one .one) (.atom entry1238))) (.nat 2))]
def expr2644 : Term Entry := (.mul (.mul .one .one) (.atom entry1284))
def expr2648 : Term Entry := (.mul (.mul .one .one) (.atom entry1170))
def expr2652 : Term Entry := (.mul (.mul .one .one) (.atom entry1173))
def expr2656 : Term Entry := (.mul (.mul .one .one) (.atom entry1177))
def expr2658 : Term Entry := (.div (.add expr2656 expr2656) (.nat 2))
def expr2660 : Term Entry := (.mul (.mul .one .one) (.atom entry1180))
def baseBlocks472 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one .one) (.atom entry1277)) (.mul (.mul .one .one) (.atom entry1212))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1275)) (.mul (.mul .one .one) (.atom entry1197))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1274)) (.mul (.mul .one .one) (.atom entry1192))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1276)) (.mul (.mul .one .one) (.atom entry1209))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1278)) (.mul (.mul .one .one) (.atom entry1224))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1279)) (.mul (.mul .one .one) (.atom entry1236))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1282)) (.mul (.mul .one .one) (.atom entry1260))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1281)) (.mul (.mul .one .one) (.atom entry1257))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1283)) (.mul (.mul .one .one) (.atom entry1272))) (.nat 2)), (.div (.add expr2644 expr2644) (.nat 2)),
  expr1802, expr1805,
  expr1808, expr1811,
  expr2228, (.div (.add expr2648 expr2648) (.nat 2)),
  expr1814, (.div (.add expr2652 expr2652) (.nat 2)),
  expr1817, expr2658,
  expr1820, (.div (.add expr2660 expr2660) (.nat 2)),
  expr1823, expr1826]
def expr2664 : Term Entry := (.mul (.mul .one .one) (.atom entry1156))
def expr2668 : Term Entry := (.mul (.mul .one .one) (.atom entry1159))
def expr2672 : Term Entry := (.mul (.mul .one .one) (.atom entry1163))
def expr2676 : Term Entry := (.mul (.mul .one .one) (.atom entry1166))
def expr2679 : Term Entry := (.mul (.mul .one .one) (.atom entry1149))
def expr2681 : Term Entry := (.div (.add expr2679 expr2679) (.nat 2))
def expr2682 : Term Entry := (.mul (.mul .one .one) (.atom entry1102))
def expr2684 : Term Entry := (.div (.add expr2682 expr2682) (.nat 2))
def expr2685 : Term Entry := (.mul (.mul .one .one) (.atom entry1076))
def expr2687 : Term Entry := (.div (.add expr2685 expr2685) (.nat 2))
def expr2688 : Term Entry := (.mul (.mul .one .one) (.atom entry1061))
def expr2690 : Term Entry := (.div (.add expr2688 expr2688) (.nat 2))
def expr2691 : Term Entry := (.mul (.mul .one .one) (.atom entry1056))
def expr2693 : Term Entry := (.div (.add expr2691 expr2691) (.nat 2))
def expr2695 : Term Entry := (.mul (.mul .one .one) (.atom entry1051))
def expr2697 : Term Entry := (.div (.add expr2695 expr2695) (.nat 2))
def expr2699 : Term Entry := (.mul (.mul .one .one) (.atom entry1048))
def expr2701 : Term Entry := (.div (.add expr2699 expr2699) (.nat 2))
def expr2702 : Term Entry := (.mul (.mul .one .one) (.atom entry1088))
def expr2704 : Term Entry := (.div (.add expr2702 expr2702) (.nat 2))
def baseBlocks496 : List (Term Entry) := [
  expr1830, expr1834,
  expr1838, expr2232,
  (.div (.add expr2664 expr2664) (.nat 2)), expr1842,
  (.div (.add expr2668 expr2668) (.nat 2)), expr1846,
  (.div (.add expr2672 expr2672) (.nat 2)), expr1850,
  (.div (.add expr2676 expr2676) (.nat 2)), expr1856,
  expr1860, expr2681,
  expr2684, expr2687,
  expr2687, expr2690,
  expr2693, expr2690,
  expr2693, expr2697,
  expr2701, expr2704]
def expr2707 : Term Entry := (.mul (.mul .one .one) (.atom entry1073))
def expr2709 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1083)) expr2707) (.nat 2))
def expr2713 : Term Entry := (.mul (.mul .one .one) (.atom entry1058))
def expr2715 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1080)) expr2713) (.nat 2))
def expr2719 : Term Entry := (.mul (.mul .one .one) (.atom entry1053))
def expr2721 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1078)) expr2719) (.nat 2))
def expr2723 : Term Entry := (.mul (.mul .one .one) (.atom entry1081))
def expr2725 : Term Entry := (.div (.add expr2723 expr2723) (.nat 2))
def expr2726 : Term Entry := (.mul (.mul .one .one) (.atom entry1124))
def expr2728 : Term Entry := (.div (.add expr2726 expr2726) (.nat 2))
def expr2729 : Term Entry := (.mul (.mul .one .one) (.atom entry1109))
def expr2731 : Term Entry := (.div (.add expr2729 expr2702) (.nat 2))
def expr2732 : Term Entry := (.mul (.mul .one .one) (.atom entry1106))
def expr2734 : Term Entry := (.div (.add expr2732 expr2707) (.nat 2))
def expr2738 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1104)) expr2713) (.nat 2))
def expr2742 : Term Entry := (.mul (.mul .one .one) (.atom entry1085))
def expr2744 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1107)) expr2742) (.nat 2))
def expr2745 : Term Entry := (.mul (.mul .one .one) (.atom entry1121))
def expr2747 : Term Entry := (.div (.add expr2745 expr2745) (.nat 2))
def expr2748 : Term Entry := (.mul (.mul .one .one) (.atom entry1136))
def expr2750 : Term Entry := (.div (.add expr2748 expr2748) (.nat 2))
def expr2752 : Term Entry := (.mul (.mul .one .one) (.atom entry1100))
def expr2754 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1131)) expr2752) (.nat 2))
def expr2756 : Term Entry := (.mul (.mul .one .one) (.atom entry1074))
def expr2758 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1128)) expr2756) (.nat 2))
def expr2762 : Term Entry := (.mul (.mul .one .one) (.atom entry1059))
def expr2764 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1126)) expr2762) (.nat 2))
def expr2770 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1129)) (.mul (.mul .one .one) (.atom entry1086))) (.nat 2))
def expr2774 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1133)) (.mul (.mul .one .one) (.atom entry1122))) (.nat 2))
def expr2775 : Term Entry := (.mul (.mul .one .one) (.atom entry1134))
def expr2777 : Term Entry := (.div (.add expr2775 expr2775) (.nat 2))
def expr2778 : Term Entry := (.mul (.mul .one .one) (.atom entry1044))
def expr2780 : Term Entry := (.div (.add expr2778 expr2778) (.nat 2))
def expr2782 : Term Entry := (.mul (.mul .one .one) (.atom entry1037))
def expr2784 : Term Entry := (.div (.add expr2782 expr2782) (.nat 2))
def expr2786 : Term Entry := (.mul (.mul .one .one) (.atom entry1034))
def expr2788 : Term Entry := (.div (.add expr2786 expr2786) (.nat 2))
def expr2790 : Term Entry := (.mul (.mul .one .one) (.atom entry1032))
def expr2792 : Term Entry := (.div (.add expr2790 expr2790) (.nat 2))
def expr2794 : Term Entry := (.mul (.mul .one .one) (.atom entry1035))
def expr2796 : Term Entry := (.div (.add expr2794 expr2794) (.nat 2))
def expr2798 : Term Entry := (.mul (.mul .one .one) (.atom entry1041))
def expr2800 : Term Entry := (.div (.add expr2798 expr2798) (.nat 2))
def expr2802 : Term Entry := (.mul (.mul .one .one) (.atom entry1042))
def expr2804 : Term Entry := (.div (.add expr2802 expr2802) (.nat 2))
def baseBlocks520 : List (Term Entry) := [
  expr2709, expr2715,
  expr2721, expr2725,
  expr2728, expr2731,
  expr2734, expr2738,
  expr2744, expr2747,
  expr2750, expr2754,
  expr2758, expr2764,
  expr2770, expr2774,
  expr2777, expr2780,
  expr2784, expr2788,
  expr2792, expr2796,
  expr2800, expr2804]
def expr2805 : Term Entry := (.mul (.mul .one .one) (.atom entry1153))
def expr2807 : Term Entry := (.div (.add expr2805 expr2805) (.nat 2))
def expr2809 : Term Entry := (.mul (.mul .one .one) (.atom entry1030))
def expr2811 : Term Entry := (.div (.add expr2809 expr2809) (.nat 2))
def expr2813 : Term Entry := (.mul (.mul .one .one) (.atom entry1023))
def expr2815 : Term Entry := (.div (.add expr2813 expr2813) (.nat 2))
def expr2817 : Term Entry := (.mul (.mul .one .one) (.atom entry1020))
def expr2819 : Term Entry := (.div (.add expr2817 expr2817) (.nat 2))
def expr2821 : Term Entry := (.mul (.mul .one .one) (.atom entry1018))
def expr2823 : Term Entry := (.div (.add expr2821 expr2821) (.nat 2))
def expr2825 : Term Entry := (.mul (.mul .one .one) (.atom entry1021))
def expr2827 : Term Entry := (.div (.add expr2825 expr2825) (.nat 2))
def expr2829 : Term Entry := (.mul (.mul .one .one) (.atom entry1027))
def expr2831 : Term Entry := (.div (.add expr2829 expr2829) (.nat 2))
def expr2833 : Term Entry := (.mul (.mul .one .one) (.atom entry1028))
def expr2835 : Term Entry := (.div (.add expr2833 expr2833) (.nat 2))
def expr2841 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1151)) (.mul (.mul .one .one) (.atom entry1152))) (.nat 2))
def expr2843 : Term Entry := (.mul (.mul .one .one) (.atom entry1150))
def expr2845 : Term Entry := (.div (.add expr2843 expr2843) (.nat 2))
def expr2846 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1149))
def expr2847 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1149))
def expr2850 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1102))
def expr2851 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1102))
def expr2853 : Term Entry := (.div (.add expr2850 expr2851) (.nat 2))
def expr2854 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1076))
def expr2855 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1076))
def expr2857 : Term Entry := (.div (.add expr2854 expr2855) (.nat 2))
def expr2861 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1061)) (.mul (.mul .one (.atom entry416)) (.atom entry1061))) (.nat 2))
def expr2862 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1088))
def expr2863 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1088))
def expr2866 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1124))
def expr2867 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1124))
def expr2869 : Term Entry := (.div (.add expr2866 expr2867) (.nat 2))
def expr2877 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1044)) (.mul (.mul .one (.atom entry416)) (.atom entry1044))) (.nat 2))
def expr2878 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1030))
def expr2879 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1030))
def expr2882 : Term Entry := (.mul expr1899 (.atom entry1149))
def expr2885 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1149))
def expr2886 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1149))
def expr2889 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1102))
def expr2890 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1102))
def expr2892 : Term Entry := (.div (.add expr2889 expr2890) (.nat 2))
def expr2893 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1076))
def expr2894 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1076))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows03

/- Erdos1020General/CodeRows04.lean -/
section FileCodeRows04
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr2896 : Term Entry := (.div (.add expr2893 expr2894) (.nat 2))
def expr2900 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1061)) (.mul (.mul .one (.atom entry1358)) (.atom entry1061))) (.nat 2))
def baseBlocks544 : List (Term Entry) := [
  expr2807, expr2811,
  expr2815, expr2819,
  expr2823, expr2827,
  expr2831, expr2835,
  expr2841, expr2845,
  (.div (.add expr2846 expr2847) (.nat 2)), expr2853,
  expr2857, expr2861,
  (.div (.add expr2862 expr2863) (.nat 2)), expr2869,
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1136)) (.mul (.mul .one (.atom entry416)) (.atom entry1136))) (.nat 2)), expr2877,
  (.div (.add expr2878 expr2879) (.nat 2)), (.div (.add expr2882 expr2882) (.nat 2)),
  (.div (.add expr2885 expr2886) (.nat 2)), expr2892,
  expr2896, expr2900]
def expr2901 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1088))
def expr2902 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1088))
def expr2905 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1124))
def expr2906 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1124))
def expr2908 : Term Entry := (.div (.add expr2905 expr2906) (.nat 2))
def expr2916 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1044)) (.mul (.mul .one (.atom entry1358)) (.atom entry1044))) (.nat 2))
def expr2917 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1030))
def expr2918 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1030))
def expr2921 : Term Entry := (.mul expr1941 (.atom entry1149))
def expr2922 : Term Entry := (.mul expr1943 (.atom entry1149))
def expr2925 : Term Entry := (.mul expr1947 (.atom entry1149))
def expr2928 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1056))
def expr2929 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1056))
def expr2931 : Term Entry := (.div (.add expr2928 expr2929) (.nat 2))
def expr2932 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1073))
def expr2946 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1037)) (.mul (.mul .one (.atom entry416)) (.atom entry1037))) (.nat 2))
def expr2947 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1023))
def expr2948 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1023))
def expr2951 : Term Entry := (.mul expr1899 (.atom entry1102))
def expr2954 : Term Entry := (.mul expr1943 (.atom entry1102))
def expr2955 : Term Entry := (.mul expr1941 (.atom entry1102))
def expr2958 : Term Entry := (.mul expr1899 (.atom entry1076))
def expr2960 : Term Entry := (.div (.add expr2958 expr2958) (.nat 2))
def expr2961 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1056))
def expr2962 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1056))
def expr2964 : Term Entry := (.div (.add expr2961 expr2962) (.nat 2))
def expr2965 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1073))
def baseBlocks568 : List (Term Entry) := [
  (.div (.add expr2901 expr2902) (.nat 2)), expr2908,
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1136)) (.mul (.mul .one (.atom entry1358)) (.atom entry1136))) (.nat 2)), expr2916,
  (.div (.add expr2917 expr2918) (.nat 2)), (.div (.add expr2921 expr2922) (.nat 2)),
  (.div (.add expr2925 expr2925) (.nat 2)), expr2853,
  expr2857, expr2861,
  expr2931, (.div (.add expr2932 (.mul (.mul .one (.atom entry416)) (.atom entry1083))) (.nat 2)),
  (.div (.add expr2862 (.mul (.mul .one (.atom entry416)) (.atom entry1109))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1100)) (.mul (.mul .one (.atom entry416)) (.atom entry1131))) (.nat 2)),
  expr2946, (.div (.add expr2947 expr2948) (.nat 2)),
  (.div (.add expr2951 expr2951) (.nat 2)), (.div (.add expr2954 expr2955) (.nat 2)),
  expr2960, expr2892,
  expr2896, expr2900,
  expr2964, (.div (.add expr2965 (.mul (.mul .one (.atom entry1358)) (.atom entry1083))) (.nat 2))]
def expr2979 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1037)) (.mul (.mul .one (.atom entry1358)) (.atom entry1037))) (.nat 2))
def expr2980 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1023))
def expr2981 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1023))
def expr2986 : Term Entry := (.mul expr1947 (.atom entry1102))
def expr2989 : Term Entry := (.mul expr1941 (.atom entry1076))
def expr2990 : Term Entry := (.mul expr1943 (.atom entry1076))
def expr2992 : Term Entry := (.div (.add expr2989 expr2990) (.nat 2))
def expr2993 : Term Entry := (.mul expr1947 (.atom entry1076))
def expr2995 : Term Entry := (.div (.add expr2993 expr2993) (.nat 2))
def expr3022 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1041)) (.mul (.mul .one (.atom entry416)) (.atom entry1041))) (.nat 2))
def expr3023 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1027))
def expr3024 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1027))
def expr3027 : Term Entry := (.mul expr1899 (.atom entry1124))
def expr3030 : Term Entry := (.mul expr1943 (.atom entry1124))
def expr3031 : Term Entry := (.mul expr1941 (.atom entry1124))
def expr3042 : Term Entry := (.mul expr1899 (.atom entry1121))
def baseBlocks592 : List (Term Entry) := [
  (.div (.add expr2901 (.mul (.mul .one (.atom entry1358)) (.atom entry1109))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1100)) (.mul (.mul .one (.atom entry1358)) (.atom entry1131))) (.nat 2)),
  expr2979, (.div (.add expr2980 expr2981) (.nat 2)),
  (.div (.add expr2955 expr2954) (.nat 2)), (.div (.add expr2986 expr2986) (.nat 2)),
  expr2992, expr2995,
  expr2869, (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1109)) expr2863) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1106)) (.mul (.mul .one (.atom entry416)) (.atom entry1073))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1104)) (.mul (.mul .one (.atom entry416)) (.atom entry1058))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1107)) (.mul (.mul .one (.atom entry416)) (.atom entry1085))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1121)) (.mul (.mul .one (.atom entry416)) (.atom entry1121))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1122)) (.mul (.mul .one (.atom entry416)) (.atom entry1133))) (.nat 2)), expr3022,
  (.div (.add expr3023 expr3024) (.nat 2)), (.div (.add expr3027 expr3027) (.nat 2)),
  (.div (.add expr3030 expr3031) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry1109)) (.mul expr1899 (.atom entry1088))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry1109)) (.mul expr1941 (.atom entry1088))) (.nat 2)), (.div (.add expr3042 expr3042) (.nat 2)),
  expr2908, (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1109)) expr2902) (.nat 2))]
def expr3071 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1041)) (.mul (.mul .one (.atom entry1358)) (.atom entry1041))) (.nat 2))
def expr3072 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1027))
def expr3073 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1027))
def expr3078 : Term Entry := (.mul expr1947 (.atom entry1124))
def expr3093 : Term Entry := (.mul expr1947 (.atom entry1121))
def expr3096 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1051))
def expr3097 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1051))
def expr3114 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1034)) (.mul (.mul .one (.atom entry416)) (.atom entry1034))) (.nat 2))
def expr3115 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1020))
def expr3116 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1020))
def baseBlocks616 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1106)) (.mul (.mul .one (.atom entry1358)) (.atom entry1073))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1104)) (.mul (.mul .one (.atom entry1358)) (.atom entry1058))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1107)) (.mul (.mul .one (.atom entry1358)) (.atom entry1085))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1121)) (.mul (.mul .one (.atom entry1358)) (.atom entry1121))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1122)) (.mul (.mul .one (.atom entry1358)) (.atom entry1133))) (.nat 2)), expr3071,
  (.div (.add expr3072 expr3073) (.nat 2)), (.div (.add expr3031 expr3030) (.nat 2)),
  (.div (.add expr3078 expr3078) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry1109)) (.mul expr1943 (.atom entry1088))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry1109)) (.mul expr1947 (.atom entry1088))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry1121)) (.mul expr1943 (.atom entry1121))) (.nat 2)),
  (.div (.add expr3093 expr3093) (.nat 2)), expr2857,
  expr2861, expr2931,
  (.div (.add expr3096 expr3097) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1058)) (.mul (.mul .one (.atom entry416)) (.atom entry1080))) (.nat 2)),
  (.div (.add expr2932 (.mul (.mul .one (.atom entry416)) (.atom entry1106))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1074)) (.mul (.mul .one (.atom entry416)) (.atom entry1128))) (.nat 2)),
  expr3114, (.div (.add expr3115 expr3116) (.nat 2)),
  expr2960, (.div (.add expr2990 expr2989) (.nat 2))]
def expr3121 : Term Entry := (.mul expr1899 (.atom entry1061))
def expr3124 : Term Entry := (.mul expr1943 (.atom entry1061))
def expr3125 : Term Entry := (.mul expr1941 (.atom entry1061))
def expr3136 : Term Entry := (.mul expr1899 (.atom entry1056))
def expr3139 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1051))
def expr3140 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1051))
def expr3157 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1034)) (.mul (.mul .one (.atom entry1358)) (.atom entry1034))) (.nat 2))
def expr3158 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1020))
def expr3159 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1020))
def expr3164 : Term Entry := (.mul expr1947 (.atom entry1061))
def expr3179 : Term Entry := (.mul expr1947 (.atom entry1056))
def baseBlocks640 : List (Term Entry) := [
  (.div (.add expr3121 expr3121) (.nat 2)), (.div (.add expr3124 expr3125) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry1073)) (.mul expr1899 (.atom entry1106))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry1073)) (.mul expr1941 (.atom entry1106))) (.nat 2)),
  (.div (.add expr3136 expr3136) (.nat 2)), expr2896,
  expr2900, expr2964,
  (.div (.add expr3139 expr3140) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1058)) (.mul (.mul .one (.atom entry1358)) (.atom entry1080))) (.nat 2)),
  (.div (.add expr2965 (.mul (.mul .one (.atom entry1358)) (.atom entry1106))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1074)) (.mul (.mul .one (.atom entry1358)) (.atom entry1128))) (.nat 2)),
  expr3157, (.div (.add expr3158 expr3159) (.nat 2)),
  expr2992, expr2995,
  (.div (.add expr3125 expr3124) (.nat 2)), (.div (.add expr3164 expr3164) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry1073)) (.mul expr1943 (.atom entry1106))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry1073)) (.mul expr1947 (.atom entry1106))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry1056)) (.mul expr1943 (.atom entry1056))) (.nat 2)), (.div (.add expr3179 expr3179) (.nat 2)),
  expr2693, expr2697]
def expr3183 : Term Entry := (.mul (.mul .one .one) (.atom entry1046))
def expr3185 : Term Entry := (.div (.add expr3183 expr3183) (.nat 2))
def expr3187 : Term Entry := (.mul (.mul .one .one) (.atom entry1049))
def expr3189 : Term Entry := (.mul (.mul .one .one) (.atom entry1077))
def expr3193 : Term Entry := (.mul (.mul .one .one) (.atom entry1103))
def expr3197 : Term Entry := (.mul (.mul .one .one) (.atom entry1054))
def expr3199 : Term Entry := (.mul (.mul .one .one) (.atom entry1125))
def expr3203 : Term Entry := (.mul (.mul .one .one) (.atom entry1031))
def expr3205 : Term Entry := (.div (.add expr3203 expr3203) (.nat 2))
def expr3207 : Term Entry := (.mul (.mul .one .one) (.atom entry1017))
def expr3209 : Term Entry := (.div (.add expr3207 expr3207) (.nat 2))
def expr3235 : Term Entry := (.mul (.mul .one .one) (.atom entry1045))
def expr3237 : Term Entry := (.div (.add expr3235 expr3235) (.nat 2))
def baseBlocks664 : List (Term Entry) := [
  expr2701, expr3185,
  (.div (.add expr3187 expr3189) (.nat 2)), (.div (.add expr2719 expr3193) (.nat 2)),
  (.div (.add expr3197 expr3199) (.nat 2)), expr3205,
  expr3209, (.div (.add expr2929 expr2928) (.nat 2)),
  (.div (.add expr2962 expr2961) (.nat 2)), (.div (.add expr3097 expr3096) (.nat 2)),
  (.div (.add expr3140 expr3139) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry1053)) (.mul (.mul (.atom entry416) .one) (.atom entry1103))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry1053)) (.mul (.mul (.atom entry1358) .one) (.atom entry1103))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry1048)) (.mul (.mul (.atom entry416) .one) (.atom entry1048))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry1048)) (.mul (.mul (.atom entry1358) .one) (.atom entry1048))) (.nat 2)), expr3237,
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1149)) (.mul (.mul .one (.atom entry1341)) (.atom entry1149))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1102)) (.mul (.mul .one (.atom entry1341)) (.atom entry1102))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1076)) (.mul (.mul .one (.atom entry1341)) (.atom entry1076))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1061)) (.mul (.mul .one (.atom entry1341)) (.atom entry1061))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1088)) (.mul (.mul .one (.atom entry1341)) (.atom entry1088))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1124)) (.mul (.mul .one (.atom entry1341)) (.atom entry1124))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1136)) (.mul (.mul .one (.atom entry1341)) (.atom entry1136))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1044)) (.mul (.mul .one (.atom entry1341)) (.atom entry1044))) (.nat 2))]
def expr3310 : Term Entry := (.mul expr2339 (.atom entry1149))
def baseBlocks688 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1030)) (.mul (.mul .one (.atom entry1341)) (.atom entry1030))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry1149)) (.mul expr2301 (.atom entry1149))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry1149)) (.mul expr2307 (.atom entry1149))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry1102)) (.mul expr2301 (.atom entry1102))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry1102)) (.mul expr2307 (.atom entry1102))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry1124)) (.mul expr2301 (.atom entry1124))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry1124)) (.mul expr2307 (.atom entry1124))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry1076)) (.mul expr2301 (.atom entry1076))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry1076)) (.mul expr2307 (.atom entry1076))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1056)) (.mul (.mul .one (.atom entry1341)) (.atom entry1056))) (.nat 2)),
  (.div (.add expr3310 expr3310) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1149)) (.mul (.mul .one (.atom entry1342)) (.atom entry1149))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1102)) (.mul (.mul .one (.atom entry1342)) (.atom entry1102))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1076)) (.mul (.mul .one (.atom entry1342)) (.atom entry1076))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1061)) (.mul (.mul .one (.atom entry1342)) (.atom entry1061))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1088)) (.mul (.mul .one (.atom entry1342)) (.atom entry1088))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1124)) (.mul (.mul .one (.atom entry1342)) (.atom entry1124))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1136)) (.mul (.mul .one (.atom entry1342)) (.atom entry1136))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1044)) (.mul (.mul .one (.atom entry1342)) (.atom entry1044))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1030)) (.mul (.mul .one (.atom entry1342)) (.atom entry1030))) (.nat 2)),
  (.div (.add (.mul expr2381 (.atom entry1149)) (.mul expr2383 (.atom entry1149))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry1149)) (.mul expr2389 (.atom entry1149))) (.nat 2)),
  (.div (.add (.mul expr2381 (.atom entry1102)) (.mul expr2383 (.atom entry1102))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry1102)) (.mul expr2389 (.atom entry1102))) (.nat 2))]
def expr3389 : Term Entry := (.mul expr2427 (.atom entry1149))
def baseBlocks712 : List (Term Entry) := [
  (.div (.add (.mul expr2381 (.atom entry1124)) (.mul expr2383 (.atom entry1124))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry1124)) (.mul expr2389 (.atom entry1124))) (.nat 2)),
  (.div (.add (.mul expr2381 (.atom entry1076)) (.mul expr2383 (.atom entry1076))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry1076)) (.mul expr2389 (.atom entry1076))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1056)) (.mul (.mul .one (.atom entry1342)) (.atom entry1056))) (.nat 2)), (.div (.add (.mul expr2421 (.atom entry1149)) (.mul expr2423 (.atom entry1149))) (.nat 2)),
  (.div (.add expr3389 expr3389) (.nat 2)), expr2681,
  expr2684, expr2687,
  expr2687, expr2690,
  expr2693, expr2690,
  expr2693, expr2697,
  expr2701, expr2693,
  expr2697, expr2701,
  expr3185, expr3237,
  (.div (.add expr2707 expr2707) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1068)) expr2713) (.nat 2))]
def expr3413 : Term Entry := (.mul (.mul .one .one) (.atom entry1064))
def expr3457 : Term Entry := (.mul (.mul .one .one) (.atom entry1094))
def baseBlocks736 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one .one) (.atom entry1065)) expr2719) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1063)) expr3187) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1062)) (.mul (.mul .one .one) (.atom entry1047))) (.nat 2)), (.div (.add expr3413 expr3413) (.nat 2)),
  expr2704, expr2709,
  expr2715, expr2721,
  (.div (.add expr3189 expr3187) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1079)) (.mul (.mul .one .one) (.atom entry1066))) (.nat 2)),
  expr2725, (.div (.add expr2752 expr2752) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1095)) expr2756) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1092)) expr2762) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1090)) expr3197) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1089)) (.mul (.mul .one .one) (.atom entry1050))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1091)) (.mul (.mul .one .one) (.atom entry1067))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1093)) (.mul (.mul .one .one) (.atom entry1082))) (.nat 2)),
  (.div (.add expr3457 expr3457) (.nat 2)), expr2728,
  expr2731, expr2734,
  expr2738, (.div (.add expr3193 expr2719) (.nat 2))]
def expr3465 : Term Entry := (.mul (.mul .one .one) (.atom entry1070))
def expr3513 : Term Entry := (.mul (.mul .one .one) (.atom entry1118))
def expr3517 : Term Entry := (.mul (.mul .one .one) (.atom entry1117))
def baseBlocks760 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one .one) (.atom entry1105)) expr3465) (.nat 2)), expr2744,
  (.div (.add (.mul (.mul .one .one) (.atom entry1108)) (.mul (.mul .one .one) (.atom entry1097))) (.nat 2)), expr2747,
  expr2747, (.div (.add (.mul (.mul .one .one) (.atom entry1116)) expr2742) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1113)) expr3465) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1111)) (.mul (.mul .one .one) (.atom entry1057))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1110)) (.mul (.mul .one .one) (.atom entry1052))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1112)) (.mul (.mul .one .one) (.atom entry1069))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1114)) (.mul (.mul .one .one) (.atom entry1084))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1115)) (.mul (.mul .one .one) (.atom entry1096))) (.nat 2)),
  (.div (.add expr3513 expr3513) (.nat 2)), (.div (.add expr3517 expr3517) (.nat 2)),
  expr2750, expr2754,
  expr2758, expr2764,
  (.div (.add expr3199 expr3197) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1127)) (.mul (.mul .one .one) (.atom entry1071))) (.nat 2)),
  expr2770, (.div (.add (.mul (.mul .one .one) (.atom entry1130)) (.mul (.mul .one .one) (.atom entry1098))) (.nat 2)),
  expr2774, (.div (.add (.mul (.mul .one .one) (.atom entry1132)) (.mul (.mul .one .one) (.atom entry1119))) (.nat 2))]
def expr3541 : Term Entry := (.mul (.mul .one .one) (.atom entry1148))
def expr3605 : Term Entry := (.mul (.mul .one .one) (.atom entry1147))
def expr3609 : Term Entry := (.mul (.mul .one .one) (.atom entry1033))
def expr3613 : Term Entry := (.mul (.mul .one .one) (.atom entry1036))
def expr3617 : Term Entry := (.mul (.mul .one .one) (.atom entry1040))
def expr3619 : Term Entry := (.div (.add expr3617 expr3617) (.nat 2))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows04

/- Erdos1020General/CodeRows05.lean -/
section FileCodeRows05
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def baseBlocks784 : List (Term Entry) := [
  expr2777, (.div (.add expr3541 expr3541) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1143)) (.mul (.mul .one .one) (.atom entry1101))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1140)) (.mul (.mul .one .one) (.atom entry1075))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1138)) (.mul (.mul .one .one) (.atom entry1060))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1137)) (.mul (.mul .one .one) (.atom entry1055))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1139)) (.mul (.mul .one .one) (.atom entry1072))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1141)) (.mul (.mul .one .one) (.atom entry1087))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1142)) (.mul (.mul .one .one) (.atom entry1099))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1145)) (.mul (.mul .one .one) (.atom entry1123))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1144)) (.mul (.mul .one .one) (.atom entry1120))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1146)) (.mul (.mul .one .one) (.atom entry1135))) (.nat 2)),
  (.div (.add expr3605 expr3605) (.nat 2)), expr2780,
  expr2784, expr2788,
  expr2792, expr3205,
  (.div (.add expr3609 expr3609) (.nat 2)), expr2796,
  (.div (.add expr3613 expr3613) (.nat 2)), expr2800,
  expr3619, expr2804]
def expr3621 : Term Entry := (.mul (.mul .one .one) (.atom entry1043))
def expr3625 : Term Entry := (.mul (.mul .one .one) (.atom entry1019))
def expr3629 : Term Entry := (.mul (.mul .one .one) (.atom entry1022))
def expr3633 : Term Entry := (.mul (.mul .one .one) (.atom entry1026))
def expr3637 : Term Entry := (.mul (.mul .one .one) (.atom entry1029))
def expr3641 : Term Entry := (.mul (.mul .one .one) (.atom entry621))
def expr3643 : Term Entry := (.div (.add expr3641 expr3641) (.nat 2))
def expr3645 : Term Entry := (.mul (.mul .one .one) (.atom entry574))
def expr3647 : Term Entry := (.div (.add expr3645 expr3645) (.nat 2))
def expr3649 : Term Entry := (.mul (.mul .one .one) (.atom entry548))
def expr3651 : Term Entry := (.div (.add expr3649 expr3649) (.nat 2))
def expr3653 : Term Entry := (.mul (.mul .one .one) (.atom entry533))
def expr3655 : Term Entry := (.div (.add expr3653 expr3653) (.nat 2))
def expr3657 : Term Entry := (.mul (.mul .one .one) (.atom entry528))
def expr3659 : Term Entry := (.div (.add expr3657 expr3657) (.nat 2))
def baseBlocks808 : List (Term Entry) := [
  (.div (.add expr3621 expr3621) (.nat 2)), expr2807,
  expr2811, expr2815,
  expr2819, expr2823,
  expr3209, (.div (.add expr3625 expr3625) (.nat 2)),
  expr2827, (.div (.add expr3629 expr3629) (.nat 2)),
  expr2831, (.div (.add expr3633 expr3633) (.nat 2)),
  expr2835, (.div (.add expr3637 expr3637) (.nat 2)),
  expr2841, expr2845,
  expr3643, expr3647,
  expr3651, expr3651,
  expr3655, expr3659,
  expr3655, expr3659]
def expr3661 : Term Entry := (.mul (.mul .one .one) (.atom entry523))
def expr3663 : Term Entry := (.div (.add expr3661 expr3661) (.nat 2))
def expr3665 : Term Entry := (.mul (.mul .one .one) (.atom entry520))
def expr3667 : Term Entry := (.div (.add expr3665 expr3665) (.nat 2))
def expr3669 : Term Entry := (.mul (.mul .one .one) (.atom entry560))
def expr3671 : Term Entry := (.div (.add expr3669 expr3669) (.nat 2))
def expr3675 : Term Entry := (.mul (.mul .one .one) (.atom entry545))
def expr3677 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry555)) expr3675) (.nat 2))
def expr3681 : Term Entry := (.mul (.mul .one .one) (.atom entry530))
def expr3683 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry552)) expr3681) (.nat 2))
def expr3687 : Term Entry := (.mul (.mul .one .one) (.atom entry525))
def expr3689 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry550)) expr3687) (.nat 2))
def expr3691 : Term Entry := (.mul (.mul .one .one) (.atom entry553))
def expr3693 : Term Entry := (.div (.add expr3691 expr3691) (.nat 2))
def expr3695 : Term Entry := (.mul (.mul .one .one) (.atom entry596))
def expr3697 : Term Entry := (.div (.add expr3695 expr3695) (.nat 2))
def expr3701 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry581)) expr3669) (.nat 2))
def expr3705 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry578)) expr3675) (.nat 2))
def expr3709 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry576)) expr3681) (.nat 2))
def expr3713 : Term Entry := (.mul (.mul .one .one) (.atom entry557))
def expr3715 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry579)) expr3713) (.nat 2))
def expr3717 : Term Entry := (.mul (.mul .one .one) (.atom entry593))
def expr3719 : Term Entry := (.div (.add expr3717 expr3717) (.nat 2))
def expr3721 : Term Entry := (.mul (.mul .one .one) (.atom entry608))
def expr3723 : Term Entry := (.div (.add expr3721 expr3721) (.nat 2))
def expr3727 : Term Entry := (.mul (.mul .one .one) (.atom entry572))
def expr3729 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry603)) expr3727) (.nat 2))
def expr3733 : Term Entry := (.mul (.mul .one .one) (.atom entry546))
def expr3735 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry600)) expr3733) (.nat 2))
def expr3739 : Term Entry := (.mul (.mul .one .one) (.atom entry531))
def expr3741 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry598)) expr3739) (.nat 2))
def expr3747 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry601)) (.mul (.mul .one .one) (.atom entry558))) (.nat 2))
def expr3753 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry605)) (.mul (.mul .one .one) (.atom entry594))) (.nat 2))
def expr3755 : Term Entry := (.mul (.mul .one .one) (.atom entry606))
def expr3757 : Term Entry := (.div (.add expr3755 expr3755) (.nat 2))
def expr3759 : Term Entry := (.mul (.mul .one .one) (.atom entry516))
def expr3761 : Term Entry := (.div (.add expr3759 expr3759) (.nat 2))
def expr3763 : Term Entry := (.mul (.mul .one .one) (.atom entry511))
def expr3765 : Term Entry := (.div (.add expr3763 expr3763) (.nat 2))
def expr3767 : Term Entry := (.mul (.mul .one .one) (.atom entry508))
def expr3769 : Term Entry := (.div (.add expr3767 expr3767) (.nat 2))
def expr3771 : Term Entry := (.mul (.mul .one .one) (.atom entry506))
def expr3773 : Term Entry := (.div (.add expr3771 expr3771) (.nat 2))
def baseBlocks832 : List (Term Entry) := [
  expr3663, expr3667,
  expr3671, expr3677,
  expr3683, expr3689,
  expr3693, expr3697,
  expr3701, expr3705,
  expr3709, expr3715,
  expr3719, expr3723,
  expr3729, expr3735,
  expr3741, expr3747,
  expr3753, expr3757,
  expr3761, expr3765,
  expr3769, expr3773]
def expr3775 : Term Entry := (.mul (.mul .one .one) (.atom entry509))
def expr3777 : Term Entry := (.div (.add expr3775 expr3775) (.nat 2))
def expr3779 : Term Entry := (.mul (.mul .one .one) (.atom entry513))
def expr3781 : Term Entry := (.div (.add expr3779 expr3779) (.nat 2))
def expr3783 : Term Entry := (.mul (.mul .one .one) (.atom entry514))
def expr3785 : Term Entry := (.div (.add expr3783 expr3783) (.nat 2))
def expr3787 : Term Entry := (.mul (.mul .one .one) (.atom entry625))
def expr3789 : Term Entry := (.div (.add expr3787 expr3787) (.nat 2))
def expr3791 : Term Entry := (.mul (.mul .one .one) (.atom entry504))
def expr3793 : Term Entry := (.div (.add expr3791 expr3791) (.nat 2))
def expr3795 : Term Entry := (.mul (.mul .one .one) (.atom entry499))
def expr3797 : Term Entry := (.div (.add expr3795 expr3795) (.nat 2))
def expr3799 : Term Entry := (.mul (.mul .one .one) (.atom entry496))
def expr3801 : Term Entry := (.div (.add expr3799 expr3799) (.nat 2))
def expr3803 : Term Entry := (.mul (.mul .one .one) (.atom entry494))
def expr3805 : Term Entry := (.div (.add expr3803 expr3803) (.nat 2))
def expr3807 : Term Entry := (.mul (.mul .one .one) (.atom entry497))
def expr3809 : Term Entry := (.div (.add expr3807 expr3807) (.nat 2))
def expr3811 : Term Entry := (.mul (.mul .one .one) (.atom entry501))
def expr3813 : Term Entry := (.div (.add expr3811 expr3811) (.nat 2))
def expr3815 : Term Entry := (.mul (.mul .one .one) (.atom entry502))
def expr3817 : Term Entry := (.div (.add expr3815 expr3815) (.nat 2))
def expr3823 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry623)) (.mul (.mul .one .one) (.atom entry624))) (.nat 2))
def expr3825 : Term Entry := (.mul (.mul .one .one) (.atom entry622))
def expr3827 : Term Entry := (.div (.add expr3825 expr3825) (.nat 2))
def expr3835 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry574)) (.mul (.mul .one (.atom entry416)) (.atom entry574))) (.nat 2))
def expr3839 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry548)) (.mul (.mul .one (.atom entry416)) (.atom entry548))) (.nat 2))
def expr3843 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry533)) (.mul (.mul .one (.atom entry416)) (.atom entry533))) (.nat 2))
def expr3844 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry560))
def expr3845 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry560))
def expr3851 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry596)) (.mul (.mul .one (.atom entry416)) (.atom entry596))) (.nat 2))
def baseBlocks856 : List (Term Entry) := [
  expr3777, expr3781,
  expr3785, expr3789,
  expr3793, expr3797,
  expr3801, expr3805,
  expr3809, expr3813,
  expr3817, expr3823,
  expr3827, (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry621)) (.mul (.mul .one (.atom entry416)) (.atom entry621))) (.nat 2)),
  expr3835, expr3839,
  expr3843, (.div (.add expr3844 expr3845) (.nat 2)),
  expr3851, (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry608)) (.mul (.mul .one (.atom entry416)) (.atom entry608))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry516)) (.mul (.mul .one (.atom entry416)) (.atom entry516))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry504)) (.mul (.mul .one (.atom entry416)) (.atom entry504))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry621)) (.mul expr1899 (.atom entry621))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry621)) (.mul (.mul .one (.atom entry1358)) (.atom entry621))) (.nat 2))]
def expr3874 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry574)) (.mul (.mul .one (.atom entry1358)) (.atom entry574))) (.nat 2))
def expr3878 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry548)) (.mul (.mul .one (.atom entry1358)) (.atom entry548))) (.nat 2))
def expr3882 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry533)) (.mul (.mul .one (.atom entry1358)) (.atom entry533))) (.nat 2))
def expr3883 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry560))
def expr3884 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry560))
def expr3890 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry596)) (.mul (.mul .one (.atom entry1358)) (.atom entry596))) (.nat 2))
def expr3910 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry528))
def expr3911 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry528))
def expr3913 : Term Entry := (.div (.add expr3910 expr3911) (.nat 2))
def expr3914 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry545))
def expr3942 : Term Entry := (.div (.add (.mul expr1899 (.atom entry548)) (.mul expr1899 (.atom entry548))) (.nat 2))
def baseBlocks880 : List (Term Entry) := [
  expr3874, expr3878,
  expr3882, (.div (.add expr3883 expr3884) (.nat 2)),
  expr3890, (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry608)) (.mul (.mul .one (.atom entry1358)) (.atom entry608))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry516)) (.mul (.mul .one (.atom entry1358)) (.atom entry516))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry504)) (.mul (.mul .one (.atom entry1358)) (.atom entry504))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry621)) (.mul expr1943 (.atom entry621))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry621)) (.mul expr1947 (.atom entry621))) (.nat 2)),
  expr3835, expr3839,
  expr3843, expr3913,
  (.div (.add expr3914 (.mul (.mul .one (.atom entry416)) (.atom entry555))) (.nat 2)), (.div (.add expr3844 (.mul (.mul .one (.atom entry416)) (.atom entry581))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry572)) (.mul (.mul .one (.atom entry416)) (.atom entry603))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry511)) (.mul (.mul .one (.atom entry416)) (.atom entry511))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry499)) (.mul (.mul .one (.atom entry416)) (.atom entry499))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry574)) (.mul expr1899 (.atom entry574))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry574)) (.mul expr1941 (.atom entry574))) (.nat 2)), expr3942,
  expr3874, expr3878]
def expr3943 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry528))
def expr3944 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry528))
def expr3946 : Term Entry := (.div (.add expr3943 expr3944) (.nat 2))
def expr3947 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry545))
def expr3974 : Term Entry := (.div (.add (.mul expr1941 (.atom entry548)) (.mul expr1943 (.atom entry548))) (.nat 2))
def expr3977 : Term Entry := (.div (.add (.mul expr1947 (.atom entry548)) (.mul expr1947 (.atom entry548))) (.nat 2))
def baseBlocks904 : List (Term Entry) := [
  expr3882, expr3946,
  (.div (.add expr3947 (.mul (.mul .one (.atom entry1358)) (.atom entry555))) (.nat 2)), (.div (.add expr3883 (.mul (.mul .one (.atom entry1358)) (.atom entry581))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry572)) (.mul (.mul .one (.atom entry1358)) (.atom entry603))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry511)) (.mul (.mul .one (.atom entry1358)) (.atom entry511))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry499)) (.mul (.mul .one (.atom entry1358)) (.atom entry499))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry574)) (.mul expr1943 (.atom entry574))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry574)) (.mul expr1947 (.atom entry574))) (.nat 2)), expr3974,
  expr3977, expr3851,
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry581)) expr3845) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry578)) (.mul (.mul .one (.atom entry416)) (.atom entry545))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry576)) (.mul (.mul .one (.atom entry416)) (.atom entry530))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry579)) (.mul (.mul .one (.atom entry416)) (.atom entry557))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry593)) (.mul (.mul .one (.atom entry416)) (.atom entry593))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry594)) (.mul (.mul .one (.atom entry416)) (.atom entry605))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry513)) (.mul (.mul .one (.atom entry416)) (.atom entry513))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry501)) (.mul (.mul .one (.atom entry416)) (.atom entry501))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry596)) (.mul expr1899 (.atom entry596))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry596)) (.mul expr1941 (.atom entry596))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry581)) (.mul expr1899 (.atom entry560))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry581)) (.mul expr1941 (.atom entry560))) (.nat 2))]
def expr4078 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry523))
def expr4079 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry523))
def baseBlocks928 : List (Term Entry) := [
  (.div (.add (.mul expr1899 (.atom entry593)) (.mul expr1899 (.atom entry593))) (.nat 2)), expr3890,
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry581)) expr3884) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry578)) (.mul (.mul .one (.atom entry1358)) (.atom entry545))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry576)) (.mul (.mul .one (.atom entry1358)) (.atom entry530))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry579)) (.mul (.mul .one (.atom entry1358)) (.atom entry557))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry593)) (.mul (.mul .one (.atom entry1358)) (.atom entry593))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry594)) (.mul (.mul .one (.atom entry1358)) (.atom entry605))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry513)) (.mul (.mul .one (.atom entry1358)) (.atom entry513))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry501)) (.mul (.mul .one (.atom entry1358)) (.atom entry501))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry596)) (.mul expr1943 (.atom entry596))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry596)) (.mul expr1947 (.atom entry596))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry581)) (.mul expr1943 (.atom entry560))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry581)) (.mul expr1947 (.atom entry560))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry593)) (.mul expr1943 (.atom entry593))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry593)) (.mul expr1947 (.atom entry593))) (.nat 2)),
  expr3839, expr3843,
  expr3913, (.div (.add expr4078 expr4079) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry530)) (.mul (.mul .one (.atom entry416)) (.atom entry552))) (.nat 2)), (.div (.add expr3914 (.mul (.mul .one (.atom entry416)) (.atom entry578))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry546)) (.mul (.mul .one (.atom entry416)) (.atom entry600))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry508)) (.mul (.mul .one (.atom entry416)) (.atom entry508))) (.nat 2))]
def expr4121 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry523))
def expr4122 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry523))
def baseBlocks952 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry496)) (.mul (.mul .one (.atom entry416)) (.atom entry496))) (.nat 2)), expr3942,
  (.div (.add (.mul expr1943 (.atom entry548)) (.mul expr1941 (.atom entry548))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry533)) (.mul expr1899 (.atom entry533))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry533)) (.mul expr1941 (.atom entry533))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry545)) (.mul expr1899 (.atom entry578))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry545)) (.mul expr1941 (.atom entry578))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry528)) (.mul expr1899 (.atom entry528))) (.nat 2)),
  expr3878, expr3882,
  expr3946, (.div (.add expr4121 expr4122) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry530)) (.mul (.mul .one (.atom entry1358)) (.atom entry552))) (.nat 2)), (.div (.add expr3947 (.mul (.mul .one (.atom entry1358)) (.atom entry578))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry546)) (.mul (.mul .one (.atom entry1358)) (.atom entry600))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry508)) (.mul (.mul .one (.atom entry1358)) (.atom entry508))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry496)) (.mul (.mul .one (.atom entry1358)) (.atom entry496))) (.nat 2)), expr3974,
  expr3977, (.div (.add (.mul expr1941 (.atom entry533)) (.mul expr1943 (.atom entry533))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry533)) (.mul expr1947 (.atom entry533))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry545)) (.mul expr1943 (.atom entry578))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry545)) (.mul expr1947 (.atom entry578))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry528)) (.mul expr1943 (.atom entry528))) (.nat 2))]
def expr4165 : Term Entry := (.mul (.mul .one .one) (.atom entry518))
def expr4167 : Term Entry := (.div (.add expr4165 expr4165) (.nat 2))
def expr4169 : Term Entry := (.mul (.mul .one .one) (.atom entry521))
def expr4171 : Term Entry := (.mul (.mul .one .one) (.atom entry549))
def expr4175 : Term Entry := (.mul (.mul .one .one) (.atom entry575))
def expr4179 : Term Entry := (.mul (.mul .one .one) (.atom entry526))
def expr4181 : Term Entry := (.mul (.mul .one .one) (.atom entry597))
def expr4185 : Term Entry := (.mul (.mul .one .one) (.atom entry505))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows05

/- Erdos1020General/CodeRows06.lean -/
section FileCodeRows06
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr4187 : Term Entry := (.div (.add expr4185 expr4185) (.nat 2))
def expr4189 : Term Entry := (.mul (.mul .one .one) (.atom entry493))
def expr4191 : Term Entry := (.div (.add expr4189 expr4189) (.nat 2))
def expr4217 : Term Entry := (.mul (.mul .one .one) (.atom entry517))
def expr4219 : Term Entry := (.div (.add expr4217 expr4217) (.nat 2))
def baseBlocks976 : List (Term Entry) := [
  (.div (.add (.mul expr1947 (.atom entry528)) (.mul expr1947 (.atom entry528))) (.nat 2)), expr3659,
  expr3663, expr3667,
  expr4167, (.div (.add expr4169 expr4171) (.nat 2)),
  (.div (.add expr3687 expr4175) (.nat 2)), (.div (.add expr4179 expr4181) (.nat 2)),
  expr4187, expr4191,
  (.div (.add expr3911 expr3910) (.nat 2)), (.div (.add expr3944 expr3943) (.nat 2)),
  (.div (.add expr4079 expr4078) (.nat 2)), (.div (.add expr4122 expr4121) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry525)) (.mul (.mul (.atom entry416) .one) (.atom entry575))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry525)) (.mul (.mul (.atom entry1358) .one) (.atom entry575))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry520)) (.mul (.mul (.atom entry416) .one) (.atom entry520))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry520)) (.mul (.mul (.atom entry1358) .one) (.atom entry520))) (.nat 2)),
  expr4219, (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry621)) (.mul (.mul .one (.atom entry1341)) (.atom entry621))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry574)) (.mul (.mul .one (.atom entry1341)) (.atom entry574))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry548)) (.mul (.mul .one (.atom entry1341)) (.atom entry548))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry533)) (.mul (.mul .one (.atom entry1341)) (.atom entry533))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry560)) (.mul (.mul .one (.atom entry1341)) (.atom entry560))) (.nat 2))]
def baseBlocks1000 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry596)) (.mul (.mul .one (.atom entry1341)) (.atom entry596))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry608)) (.mul (.mul .one (.atom entry1341)) (.atom entry608))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry516)) (.mul (.mul .one (.atom entry1341)) (.atom entry516))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry504)) (.mul (.mul .one (.atom entry1341)) (.atom entry504))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry621)) (.mul expr2301 (.atom entry621))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry621)) (.mul expr2307 (.atom entry621))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry574)) (.mul expr2301 (.atom entry574))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry574)) (.mul expr2307 (.atom entry574))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry596)) (.mul expr2301 (.atom entry596))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry596)) (.mul expr2307 (.atom entry596))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry548)) (.mul expr2301 (.atom entry548))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry548)) (.mul expr2307 (.atom entry548))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry528)) (.mul (.mul .one (.atom entry1341)) (.atom entry528))) (.nat 2)), (.div (.add (.mul expr2339 (.atom entry621)) (.mul expr2339 (.atom entry621))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry621)) (.mul (.mul .one (.atom entry1342)) (.atom entry621))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry574)) (.mul (.mul .one (.atom entry1342)) (.atom entry574))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry548)) (.mul (.mul .one (.atom entry1342)) (.atom entry548))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry533)) (.mul (.mul .one (.atom entry1342)) (.atom entry533))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry560)) (.mul (.mul .one (.atom entry1342)) (.atom entry560))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry596)) (.mul (.mul .one (.atom entry1342)) (.atom entry596))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry608)) (.mul (.mul .one (.atom entry1342)) (.atom entry608))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry516)) (.mul (.mul .one (.atom entry1342)) (.atom entry516))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry504)) (.mul (.mul .one (.atom entry1342)) (.atom entry504))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry621)) (.mul expr2383 (.atom entry621))) (.nat 2))]
def baseBlocks1024 : List (Term Entry) := [
  (.div (.add (.mul expr2387 (.atom entry621)) (.mul expr2389 (.atom entry621))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry574)) (.mul expr2383 (.atom entry574))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry574)) (.mul expr2389 (.atom entry574))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry596)) (.mul expr2383 (.atom entry596))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry596)) (.mul expr2389 (.atom entry596))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry548)) (.mul expr2383 (.atom entry548))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry548)) (.mul expr2389 (.atom entry548))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry528)) (.mul (.mul .one (.atom entry1342)) (.atom entry528))) (.nat 2)),
  (.div (.add (.mul expr2421 (.atom entry621)) (.mul expr2423 (.atom entry621))) (.nat 2)), (.div (.add (.mul expr2427 (.atom entry621)) (.mul expr2427 (.atom entry621))) (.nat 2)),
  expr3643, expr3647,
  expr3651, expr3651,
  expr3655, expr3659,
  expr3655, expr3659,
  expr3663, expr3667,
  expr3659, expr3663,
  expr3667, expr4167]
def expr4395 : Term Entry := (.mul (.mul .one .one) (.atom entry536))
def expr4439 : Term Entry := (.mul (.mul .one .one) (.atom entry566))
def baseBlocks1048 : List (Term Entry) := [
  expr4219, (.div (.add expr3675 expr3675) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry540)) expr3681) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry537)) expr3687) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry535)) expr4169) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry534)) (.mul (.mul .one .one) (.atom entry519))) (.nat 2)),
  (.div (.add expr4395 expr4395) (.nat 2)), expr3671,
  expr3677, expr3683,
  expr3689, (.div (.add expr4171 expr4169) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry551)) (.mul (.mul .one .one) (.atom entry538))) (.nat 2)), expr3693,
  (.div (.add expr3727 expr3727) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry567)) expr3733) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry564)) expr3739) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry562)) expr4179) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry561)) (.mul (.mul .one .one) (.atom entry522))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry563)) (.mul (.mul .one .one) (.atom entry539))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry565)) (.mul (.mul .one .one) (.atom entry554))) (.nat 2)), (.div (.add expr4439 expr4439) (.nat 2)),
  expr3697, expr3701]
def expr4447 : Term Entry := (.mul (.mul .one .one) (.atom entry542))
def expr4495 : Term Entry := (.mul (.mul .one .one) (.atom entry590))
def expr4499 : Term Entry := (.mul (.mul .one .one) (.atom entry589))
def baseBlocks1072 : List (Term Entry) := [
  expr3705, expr3709,
  (.div (.add expr4175 expr3687) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry577)) expr4447) (.nat 2)),
  expr3715, (.div (.add (.mul (.mul .one .one) (.atom entry580)) (.mul (.mul .one .one) (.atom entry569))) (.nat 2)),
  expr3719, expr3719,
  (.div (.add (.mul (.mul .one .one) (.atom entry588)) expr3713) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry585)) expr4447) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry583)) (.mul (.mul .one .one) (.atom entry529))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry582)) (.mul (.mul .one .one) (.atom entry524))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry584)) (.mul (.mul .one .one) (.atom entry541))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry586)) (.mul (.mul .one .one) (.atom entry556))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry587)) (.mul (.mul .one .one) (.atom entry568))) (.nat 2)), (.div (.add expr4495 expr4495) (.nat 2)),
  (.div (.add expr4499 expr4499) (.nat 2)), expr3723,
  expr3729, expr3735,
  expr3741, (.div (.add expr4181 expr4179) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry599)) (.mul (.mul .one .one) (.atom entry543))) (.nat 2)), expr3747]
def expr4523 : Term Entry := (.mul (.mul .one .one) (.atom entry620))
def expr4587 : Term Entry := (.mul (.mul .one .one) (.atom entry619))
def expr4591 : Term Entry := (.mul (.mul .one .one) (.atom entry507))
def expr4595 : Term Entry := (.mul (.mul .one .one) (.atom entry510))
def baseBlocks1096 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one .one) (.atom entry602)) (.mul (.mul .one .one) (.atom entry570))) (.nat 2)), expr3753,
  (.div (.add (.mul (.mul .one .one) (.atom entry604)) (.mul (.mul .one .one) (.atom entry591))) (.nat 2)), expr3757,
  (.div (.add expr4523 expr4523) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry615)) (.mul (.mul .one .one) (.atom entry573))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry612)) (.mul (.mul .one .one) (.atom entry547))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry610)) (.mul (.mul .one .one) (.atom entry532))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry609)) (.mul (.mul .one .one) (.atom entry527))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry611)) (.mul (.mul .one .one) (.atom entry544))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry613)) (.mul (.mul .one .one) (.atom entry559))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry614)) (.mul (.mul .one .one) (.atom entry571))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry617)) (.mul (.mul .one .one) (.atom entry595))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry616)) (.mul (.mul .one .one) (.atom entry592))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry618)) (.mul (.mul .one .one) (.atom entry607))) (.nat 2)), (.div (.add expr4587 expr4587) (.nat 2)),
  expr3761, expr3765,
  expr3769, expr3773,
  expr4187, (.div (.add expr4591 expr4591) (.nat 2)),
  expr3777, (.div (.add expr4595 expr4595) (.nat 2))]
def expr4599 : Term Entry := (.mul (.mul .one .one) (.atom entry512))
def expr4603 : Term Entry := (.mul (.mul .one .one) (.atom entry515))
def expr4607 : Term Entry := (.mul (.mul .one .one) (.atom entry495))
def expr4611 : Term Entry := (.mul (.mul .one .one) (.atom entry498))
def expr4615 : Term Entry := (.mul (.mul .one .one) (.atom entry500))
def expr4619 : Term Entry := (.mul (.mul .one .one) (.atom entry503))
def expr4622 : Term Entry := (.mul (.mul .one .one) (.atom entry863))
def expr4624 : Term Entry := (.div (.add expr4622 expr4622) (.nat 2))
def expr4625 : Term Entry := (.mul (.mul .one .one) (.atom entry808))
def expr4627 : Term Entry := (.div (.add expr4625 expr4625) (.nat 2))
def expr4628 : Term Entry := (.mul (.mul .one .one) (.atom entry777))
def expr4630 : Term Entry := (.div (.add expr4628 expr4628) (.nat 2))
def expr4631 : Term Entry := (.mul (.mul .one .one) (.atom entry759))
def expr4633 : Term Entry := (.div (.add expr4631 expr4631) (.nat 2))
def baseBlocks1120 : List (Term Entry) := [
  expr3781, (.div (.add expr4599 expr4599) (.nat 2)),
  expr3785, (.div (.add expr4603 expr4603) (.nat 2)),
  expr3789, expr3793,
  expr3797, expr3801,
  expr3805, expr4191,
  (.div (.add expr4607 expr4607) (.nat 2)), expr3809,
  (.div (.add expr4611 expr4611) (.nat 2)), expr3813,
  (.div (.add expr4615 expr4615) (.nat 2)), expr3817,
  (.div (.add expr4619 expr4619) (.nat 2)), expr3823,
  expr3827, expr4624,
  expr4627, expr4630,
  expr4630, expr4633]
def expr4634 : Term Entry := (.mul (.mul .one .one) (.atom entry752))
def expr4636 : Term Entry := (.div (.add expr4634 expr4634) (.nat 2))
def expr4638 : Term Entry := (.mul (.mul .one .one) (.atom entry747))
def expr4640 : Term Entry := (.div (.add expr4638 expr4638) (.nat 2))
def expr4642 : Term Entry := (.mul (.mul .one .one) (.atom entry744))
def expr4644 : Term Entry := (.div (.add expr4642 expr4642) (.nat 2))
def expr4645 : Term Entry := (.mul (.mul .one .one) (.atom entry791))
def expr4647 : Term Entry := (.div (.add expr4645 expr4645) (.nat 2))
def expr4649 : Term Entry := (.mul (.mul .one .one) (.atom entry771))
def expr4651 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry784)) expr4649) (.nat 2))
def expr4655 : Term Entry := (.mul (.mul .one .one) (.atom entry755))
def expr4657 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry781)) expr4655) (.nat 2))
def expr4661 : Term Entry := (.mul (.mul .one .one) (.atom entry749))
def expr4663 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry779)) expr4661) (.nat 2))
def expr4665 : Term Entry := (.mul (.mul .one .one) (.atom entry782))
def expr4667 : Term Entry := (.div (.add expr4665 expr4665) (.nat 2))
def expr4668 : Term Entry := (.mul (.mul .one .one) (.atom entry833))
def expr4670 : Term Entry := (.div (.add expr4668 expr4668) (.nat 2))
def expr4671 : Term Entry := (.mul (.mul .one .one) (.atom entry815))
def expr4673 : Term Entry := (.div (.add expr4671 expr4645) (.nat 2))
def expr4674 : Term Entry := (.mul (.mul .one .one) (.atom entry812))
def expr4676 : Term Entry := (.div (.add expr4674 expr4649) (.nat 2))
def expr4680 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry810)) expr4655) (.nat 2))
def expr4684 : Term Entry := (.mul (.mul .one .one) (.atom entry787))
def expr4686 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry813)) expr4684) (.nat 2))
def expr4687 : Term Entry := (.mul (.mul .one .one) (.atom entry827))
def expr4689 : Term Entry := (.div (.add expr4687 expr4687) (.nat 2))
def expr4690 : Term Entry := (.mul (.mul .one .one) (.atom entry846))
def expr4692 : Term Entry := (.div (.add expr4690 expr4690) (.nat 2))
def expr4694 : Term Entry := (.mul (.mul .one .one) (.atom entry803))
def expr4696 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry840)) expr4694) (.nat 2))
def expr4698 : Term Entry := (.mul (.mul .one .one) (.atom entry773))
def expr4700 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry837)) expr4698) (.nat 2))
def expr4704 : Term Entry := (.mul (.mul .one .one) (.atom entry756))
def expr4706 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry835)) expr4704) (.nat 2))
def expr4712 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry838)) (.mul (.mul .one .one) (.atom entry788))) (.nat 2))
def expr4716 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry842)) (.mul (.mul .one .one) (.atom entry829))) (.nat 2))
def expr4718 : Term Entry := (.mul (.mul .one .one) (.atom entry843))
def expr4720 : Term Entry := (.div (.add expr4718 expr4718) (.nat 2))
def expr4721 : Term Entry := (.mul (.mul .one .one) (.atom entry725))
def expr4723 : Term Entry := (.div (.add expr4721 expr4721) (.nat 2))
def baseBlocks1144 : List (Term Entry) := [
  expr4636, expr4633,
  expr4636, expr4640,
  expr4644, expr4647,
  expr4651, expr4657,
  expr4663, expr4667,
  expr4670, expr4673,
  expr4676, expr4680,
  expr4686, expr4689,
  expr4692, expr4696,
  expr4700, expr4706,
  expr4712, expr4716,
  expr4720, expr4723]
def expr4724 : Term Entry := (.mul (.mul .one .one) (.atom entry718))
def expr4726 : Term Entry := (.div (.add expr4724 expr4724) (.nat 2))
def expr4727 : Term Entry := (.mul (.mul .one .one) (.atom entry715))
def expr4729 : Term Entry := (.div (.add expr4727 expr4727) (.nat 2))
def expr4730 : Term Entry := (.mul (.mul .one .one) (.atom entry713))
def expr4732 : Term Entry := (.div (.add expr4730 expr4730) (.nat 2))
def expr4733 : Term Entry := (.mul (.mul .one .one) (.atom entry716))
def expr4735 : Term Entry := (.div (.add expr4733 expr4733) (.nat 2))
def expr4736 : Term Entry := (.mul (.mul .one .one) (.atom entry722))
def expr4738 : Term Entry := (.div (.add expr4736 expr4736) (.nat 2))
def expr4739 : Term Entry := (.mul (.mul .one .one) (.atom entry723))
def expr4741 : Term Entry := (.div (.add expr4739 expr4739) (.nat 2))
def expr4743 : Term Entry := (.mul (.mul .one .one) (.atom entry867))
def expr4745 : Term Entry := (.div (.add expr4743 expr4743) (.nat 2))
def expr4747 : Term Entry := (.mul (.mul .one .one) (.atom entry711))
def expr4749 : Term Entry := (.div (.add expr4747 expr4747) (.nat 2))
def expr4751 : Term Entry := (.mul (.mul .one .one) (.atom entry704))
def expr4753 : Term Entry := (.div (.add expr4751 expr4751) (.nat 2))
def expr4755 : Term Entry := (.mul (.mul .one .one) (.atom entry701))
def expr4757 : Term Entry := (.div (.add expr4755 expr4755) (.nat 2))
def expr4759 : Term Entry := (.mul (.mul .one .one) (.atom entry699))
def expr4761 : Term Entry := (.div (.add expr4759 expr4759) (.nat 2))
def expr4763 : Term Entry := (.mul (.mul .one .one) (.atom entry702))
def expr4765 : Term Entry := (.div (.add expr4763 expr4763) (.nat 2))
def expr4767 : Term Entry := (.mul (.mul .one .one) (.atom entry708))
def expr4769 : Term Entry := (.div (.add expr4767 expr4767) (.nat 2))
def expr4771 : Term Entry := (.mul (.mul .one .one) (.atom entry709))
def expr4773 : Term Entry := (.div (.add expr4771 expr4771) (.nat 2))
def expr4779 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry865)) (.mul (.mul .one .one) (.atom entry866))) (.nat 2))
def expr4781 : Term Entry := (.mul (.mul .one .one) (.atom entry864))
def expr4783 : Term Entry := (.div (.add expr4781 expr4781) (.nat 2))
def expr4784 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry863))
def expr4785 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry863))
def expr4788 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry808))
def expr4789 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry808))
def expr4791 : Term Entry := (.div (.add expr4788 expr4789) (.nat 2))
def expr4792 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry777))
def expr4793 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry777))
def expr4795 : Term Entry := (.div (.add expr4792 expr4793) (.nat 2))
def expr4799 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry759)) (.mul (.mul .one (.atom entry416)) (.atom entry759))) (.nat 2))
def expr4800 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry791))
def expr4801 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry791))
def expr4804 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry833))
def expr4805 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry833))
def expr4807 : Term Entry := (.div (.add expr4804 expr4805) (.nat 2))
def expr4812 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry725))
def expr4813 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry725))
def baseBlocks1168 : List (Term Entry) := [
  expr4726, expr4729,
  expr4732, expr4735,
  expr4738, expr4741,
  expr4745, expr4749,
  expr4753, expr4757,
  expr4761, expr4765,
  expr4769, expr4773,
  expr4779, expr4783,
  (.div (.add expr4784 expr4785) (.nat 2)), expr4791,
  expr4795, expr4799,
  (.div (.add expr4800 expr4801) (.nat 2)), expr4807,
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry846)) (.mul (.mul .one (.atom entry416)) (.atom entry846))) (.nat 2)), (.div (.add expr4812 expr4813) (.nat 2))]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows06

/- Erdos1020General/CodeRows07.lean -/
section FileCodeRows07
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr4816 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry711))
def expr4817 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry711))
def expr4823 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry863))
def expr4824 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry863))
def expr4827 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry808))
def expr4828 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry808))
def expr4830 : Term Entry := (.div (.add expr4827 expr4828) (.nat 2))
def expr4831 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry777))
def expr4832 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry777))
def expr4834 : Term Entry := (.div (.add expr4831 expr4832) (.nat 2))
def expr4838 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry759)) (.mul (.mul .one (.atom entry1358)) (.atom entry759))) (.nat 2))
def expr4839 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry791))
def expr4840 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry791))
def expr4843 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry833))
def expr4844 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry833))
def expr4846 : Term Entry := (.div (.add expr4843 expr4844) (.nat 2))
def expr4851 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry725))
def expr4852 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry725))
def expr4855 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry711))
def expr4856 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry711))
def expr4866 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry752))
def expr4867 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry752))
def expr4869 : Term Entry := (.div (.add expr4866 expr4867) (.nat 2))
def expr4870 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry771))
def expr4881 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry718))
def expr4882 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry718))
def expr4885 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry704))
def expr4886 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry704))
def baseBlocks1192 : List (Term Entry) := [
  (.div (.add expr4816 expr4817) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry863)) (.mul expr1899 (.atom entry863))) (.nat 2)),
  (.div (.add expr4823 expr4824) (.nat 2)), expr4830,
  expr4834, expr4838,
  (.div (.add expr4839 expr4840) (.nat 2)), expr4846,
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry846)) (.mul (.mul .one (.atom entry1358)) (.atom entry846))) (.nat 2)), (.div (.add expr4851 expr4852) (.nat 2)),
  (.div (.add expr4855 expr4856) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry863)) (.mul expr1943 (.atom entry863))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry863)) (.mul expr1947 (.atom entry863))) (.nat 2)), expr4791,
  expr4795, expr4799,
  expr4869, (.div (.add expr4870 (.mul (.mul .one (.atom entry416)) (.atom entry784))) (.nat 2)),
  (.div (.add expr4800 (.mul (.mul .one (.atom entry416)) (.atom entry815))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry803)) (.mul (.mul .one (.atom entry416)) (.atom entry840))) (.nat 2)),
  (.div (.add expr4881 expr4882) (.nat 2)), (.div (.add expr4885 expr4886) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry808)) (.mul expr1899 (.atom entry808))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry808)) (.mul expr1941 (.atom entry808))) (.nat 2))]
def expr4898 : Term Entry := (.div (.add (.mul expr1899 (.atom entry777)) (.mul expr1899 (.atom entry777))) (.nat 2))
def expr4899 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry752))
def expr4900 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry752))
def expr4902 : Term Entry := (.div (.add expr4899 expr4900) (.nat 2))
def expr4903 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry771))
def expr4914 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry718))
def expr4915 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry718))
def expr4918 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry704))
def expr4919 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry704))
def expr4930 : Term Entry := (.div (.add (.mul expr1941 (.atom entry777)) (.mul expr1943 (.atom entry777))) (.nat 2))
def expr4933 : Term Entry := (.div (.add (.mul expr1947 (.atom entry777)) (.mul expr1947 (.atom entry777))) (.nat 2))
def expr4957 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry722))
def expr4958 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry722))
def expr4961 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry708))
def expr4962 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry708))
def baseBlocks1216 : List (Term Entry) := [
  expr4898, expr4830,
  expr4834, expr4838,
  expr4902, (.div (.add expr4903 (.mul (.mul .one (.atom entry1358)) (.atom entry784))) (.nat 2)),
  (.div (.add expr4839 (.mul (.mul .one (.atom entry1358)) (.atom entry815))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry803)) (.mul (.mul .one (.atom entry1358)) (.atom entry840))) (.nat 2)),
  (.div (.add expr4914 expr4915) (.nat 2)), (.div (.add expr4918 expr4919) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry808)) (.mul expr1943 (.atom entry808))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry808)) (.mul expr1947 (.atom entry808))) (.nat 2)),
  expr4930, expr4933,
  expr4807, (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry815)) expr4801) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry812)) (.mul (.mul .one (.atom entry416)) (.atom entry771))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry810)) (.mul (.mul .one (.atom entry416)) (.atom entry755))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry813)) (.mul (.mul .one (.atom entry416)) (.atom entry787))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry827)) (.mul (.mul .one (.atom entry416)) (.atom entry827))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry829)) (.mul (.mul .one (.atom entry416)) (.atom entry842))) (.nat 2)), (.div (.add expr4957 expr4958) (.nat 2)),
  (.div (.add expr4961 expr4962) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry833)) (.mul expr1899 (.atom entry833))) (.nat 2))]
def expr5006 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry722))
def expr5007 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry722))
def expr5010 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry708))
def expr5011 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry708))
def expr5034 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry747))
def expr5035 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry747))
def baseBlocks1240 : List (Term Entry) := [
  (.div (.add (.mul expr1943 (.atom entry833)) (.mul expr1941 (.atom entry833))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry815)) (.mul expr1899 (.atom entry791))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry815)) (.mul expr1941 (.atom entry791))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry827)) (.mul expr1899 (.atom entry827))) (.nat 2)),
  expr4846, (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry815)) expr4840) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry812)) (.mul (.mul .one (.atom entry1358)) (.atom entry771))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry810)) (.mul (.mul .one (.atom entry1358)) (.atom entry755))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry813)) (.mul (.mul .one (.atom entry1358)) (.atom entry787))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry827)) (.mul (.mul .one (.atom entry1358)) (.atom entry827))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry829)) (.mul (.mul .one (.atom entry1358)) (.atom entry842))) (.nat 2)), (.div (.add expr5006 expr5007) (.nat 2)),
  (.div (.add expr5010 expr5011) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry833)) (.mul expr1943 (.atom entry833))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry833)) (.mul expr1947 (.atom entry833))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry815)) (.mul expr1943 (.atom entry791))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry815)) (.mul expr1947 (.atom entry791))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry827)) (.mul expr1943 (.atom entry827))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry827)) (.mul expr1947 (.atom entry827))) (.nat 2)), expr4795,
  expr4799, expr4869,
  (.div (.add expr5034 expr5035) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry755)) (.mul (.mul .one (.atom entry416)) (.atom entry781))) (.nat 2))]
def expr5049 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry715))
def expr5050 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry715))
def expr5053 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry701))
def expr5054 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry701))
def expr5077 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry747))
def expr5078 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry747))
def expr5092 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry715))
def expr5093 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry715))
def expr5096 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry701))
def expr5097 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry701))
def baseBlocks1264 : List (Term Entry) := [
  (.div (.add expr4870 (.mul (.mul .one (.atom entry416)) (.atom entry812))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry773)) (.mul (.mul .one (.atom entry416)) (.atom entry837))) (.nat 2)),
  (.div (.add expr5049 expr5050) (.nat 2)), (.div (.add expr5053 expr5054) (.nat 2)),
  expr4898, (.div (.add (.mul expr1943 (.atom entry777)) (.mul expr1941 (.atom entry777))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry759)) (.mul expr1899 (.atom entry759))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry759)) (.mul expr1941 (.atom entry759))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry771)) (.mul expr1899 (.atom entry812))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry771)) (.mul expr1941 (.atom entry812))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry752)) (.mul expr1899 (.atom entry752))) (.nat 2)), expr4834,
  expr4838, expr4902,
  (.div (.add expr5077 expr5078) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry755)) (.mul (.mul .one (.atom entry1358)) (.atom entry781))) (.nat 2)),
  (.div (.add expr4903 (.mul (.mul .one (.atom entry1358)) (.atom entry812))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry773)) (.mul (.mul .one (.atom entry1358)) (.atom entry837))) (.nat 2)),
  (.div (.add expr5092 expr5093) (.nat 2)), (.div (.add expr5096 expr5097) (.nat 2)),
  expr4930, expr4933,
  (.div (.add (.mul expr1941 (.atom entry759)) (.mul expr1943 (.atom entry759))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry759)) (.mul expr1947 (.atom entry759))) (.nat 2))]
def expr5121 : Term Entry := (.mul (.mul .one .one) (.atom entry742))
def expr5123 : Term Entry := (.div (.add expr5121 expr5121) (.nat 2))
def expr5125 : Term Entry := (.mul (.mul .one .one) (.atom entry745))
def expr5127 : Term Entry := (.mul (.mul .one .one) (.atom entry778))
def expr5131 : Term Entry := (.mul (.mul .one .one) (.atom entry809))
def expr5135 : Term Entry := (.mul (.mul .one .one) (.atom entry750))
def expr5137 : Term Entry := (.mul (.mul .one .one) (.atom entry834))
def expr5141 : Term Entry := (.mul (.mul .one .one) (.atom entry712))
def expr5143 : Term Entry := (.div (.add expr5141 expr5141) (.nat 2))
def expr5145 : Term Entry := (.mul (.mul .one .one) (.atom entry698))
def expr5147 : Term Entry := (.div (.add expr5145 expr5145) (.nat 2))
def expr5173 : Term Entry := (.mul (.mul .one .one) (.atom entry741))
def expr5175 : Term Entry := (.div (.add expr5173 expr5173) (.nat 2))
def baseBlocks1288 : List (Term Entry) := [
  (.div (.add (.mul expr1941 (.atom entry771)) (.mul expr1943 (.atom entry812))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry771)) (.mul expr1947 (.atom entry812))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry752)) (.mul expr1943 (.atom entry752))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry752)) (.mul expr1947 (.atom entry752))) (.nat 2)),
  expr4636, expr4640,
  expr4644, expr5123,
  (.div (.add expr5125 expr5127) (.nat 2)), (.div (.add expr4661 expr5131) (.nat 2)),
  (.div (.add expr5135 expr5137) (.nat 2)), expr5143,
  expr5147, (.div (.add expr4867 expr4866) (.nat 2)),
  (.div (.add expr4900 expr4899) (.nat 2)), (.div (.add expr5035 expr5034) (.nat 2)),
  (.div (.add expr5078 expr5077) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry749)) (.mul (.mul (.atom entry416) .one) (.atom entry809))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry749)) (.mul (.mul (.atom entry1358) .one) (.atom entry809))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry744)) (.mul (.mul (.atom entry416) .one) (.atom entry744))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry744)) (.mul (.mul (.atom entry1358) .one) (.atom entry744))) (.nat 2)), expr5175,
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry863)) (.mul (.mul .one (.atom entry1341)) (.atom entry863))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry808)) (.mul (.mul .one (.atom entry1341)) (.atom entry808))) (.nat 2))]
def baseBlocks1312 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry777)) (.mul (.mul .one (.atom entry1341)) (.atom entry777))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry759)) (.mul (.mul .one (.atom entry1341)) (.atom entry759))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry791)) (.mul (.mul .one (.atom entry1341)) (.atom entry791))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry833)) (.mul (.mul .one (.atom entry1341)) (.atom entry833))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry846)) (.mul (.mul .one (.atom entry1341)) (.atom entry846))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry725)) (.mul (.mul .one (.atom entry1341)) (.atom entry725))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry711)) (.mul (.mul .one (.atom entry1341)) (.atom entry711))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry863)) (.mul expr2301 (.atom entry863))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry863)) (.mul expr2307 (.atom entry863))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry808)) (.mul expr2301 (.atom entry808))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry808)) (.mul expr2307 (.atom entry808))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry833)) (.mul expr2301 (.atom entry833))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry833)) (.mul expr2307 (.atom entry833))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry777)) (.mul expr2301 (.atom entry777))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry777)) (.mul expr2307 (.atom entry777))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry752)) (.mul (.mul .one (.atom entry1341)) (.atom entry752))) (.nat 2)),
  (.div (.add (.mul expr2339 (.atom entry863)) (.mul expr2339 (.atom entry863))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry863)) (.mul (.mul .one (.atom entry1342)) (.atom entry863))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry808)) (.mul (.mul .one (.atom entry1342)) (.atom entry808))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry777)) (.mul (.mul .one (.atom entry1342)) (.atom entry777))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry759)) (.mul (.mul .one (.atom entry1342)) (.atom entry759))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry791)) (.mul (.mul .one (.atom entry1342)) (.atom entry791))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry833)) (.mul (.mul .one (.atom entry1342)) (.atom entry833))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry846)) (.mul (.mul .one (.atom entry1342)) (.atom entry846))) (.nat 2))]
def baseBlocks1336 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry725)) (.mul (.mul .one (.atom entry1342)) (.atom entry725))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry711)) (.mul (.mul .one (.atom entry1342)) (.atom entry711))) (.nat 2)),
  (.div (.add (.mul expr2381 (.atom entry863)) (.mul expr2383 (.atom entry863))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry863)) (.mul expr2389 (.atom entry863))) (.nat 2)),
  (.div (.add (.mul expr2381 (.atom entry808)) (.mul expr2383 (.atom entry808))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry808)) (.mul expr2389 (.atom entry808))) (.nat 2)),
  (.div (.add (.mul expr2381 (.atom entry833)) (.mul expr2383 (.atom entry833))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry833)) (.mul expr2389 (.atom entry833))) (.nat 2)),
  (.div (.add (.mul expr2381 (.atom entry777)) (.mul expr2383 (.atom entry777))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry777)) (.mul expr2389 (.atom entry777))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry752)) (.mul (.mul .one (.atom entry1342)) (.atom entry752))) (.nat 2)), (.div (.add (.mul expr2421 (.atom entry863)) (.mul expr2423 (.atom entry863))) (.nat 2)),
  (.div (.add (.mul expr2427 (.atom entry863)) (.mul expr2427 (.atom entry863))) (.nat 2)), expr4624,
  expr4627, expr4630,
  expr4630, expr4633,
  expr4636, expr4633,
  expr4636, expr4640,
  expr4644, expr4636]
def expr5351 : Term Entry := (.mul (.mul .one .one) (.atom entry762))
def baseBlocks1360 : List (Term Entry) := [
  expr4640, expr4644,
  expr5123, expr5175,
  (.div (.add expr4649 expr4649) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry766)) expr4655) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry763)) expr4661) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry761)) expr5125) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry760)) (.mul (.mul .one .one) (.atom entry743))) (.nat 2)), (.div (.add expr5351 expr5351) (.nat 2)),
  expr4647, expr4651,
  expr4657, expr4663,
  (.div (.add expr5127 expr5125) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry780)) (.mul (.mul .one .one) (.atom entry764))) (.nat 2)),
  expr4667, (.div (.add expr4694 expr4694) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry798)) expr4698) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry795)) expr4704) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry793)) expr5135) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry792)) (.mul (.mul .one .one) (.atom entry746))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry794)) (.mul (.mul .one .one) (.atom entry765))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry796)) (.mul (.mul .one .one) (.atom entry783))) (.nat 2))]
def expr5395 : Term Entry := (.mul (.mul .one .one) (.atom entry797))
def expr5403 : Term Entry := (.mul (.mul .one .one) (.atom entry768))
def expr5451 : Term Entry := (.mul (.mul .one .one) (.atom entry824))
def expr5455 : Term Entry := (.mul (.mul .one .one) (.atom entry823))
def baseBlocks1384 : List (Term Entry) := [
  (.div (.add expr5395 expr5395) (.nat 2)), expr4670,
  expr4673, expr4676,
  expr4680, (.div (.add expr5131 expr4661) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry811)) expr5403) (.nat 2)), expr4686,
  (.div (.add (.mul (.mul .one .one) (.atom entry814)) (.mul (.mul .one .one) (.atom entry800))) (.nat 2)), expr4689,
  expr4689, (.div (.add (.mul (.mul .one .one) (.atom entry822)) expr4684) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry819)) expr5403) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry817)) (.mul (.mul .one .one) (.atom entry753))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry816)) (.mul (.mul .one .one) (.atom entry748))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry818)) (.mul (.mul .one .one) (.atom entry767))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry820)) (.mul (.mul .one .one) (.atom entry785))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry821)) (.mul (.mul .one .one) (.atom entry799))) (.nat 2)),
  (.div (.add expr5451 expr5451) (.nat 2)), (.div (.add expr5455 expr5455) (.nat 2)),
  expr4692, expr4696,
  expr4700, expr4706]
def expr5479 : Term Entry := (.mul (.mul .one .one) (.atom entry858))
def expr5543 : Term Entry := (.mul (.mul .one .one) (.atom entry857))
def baseBlocks1408 : List (Term Entry) := [
  (.div (.add expr5137 expr5135) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry836)) (.mul (.mul .one .one) (.atom entry769))) (.nat 2)),
  expr4712, (.div (.add (.mul (.mul .one .one) (.atom entry839)) (.mul (.mul .one .one) (.atom entry801))) (.nat 2)),
  expr4716, (.div (.add (.mul (.mul .one .one) (.atom entry841)) (.mul (.mul .one .one) (.atom entry825))) (.nat 2)),
  expr4720, (.div (.add expr5479 expr5479) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry853)) (.mul (.mul .one .one) (.atom entry804))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry850)) (.mul (.mul .one .one) (.atom entry774))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry848)) (.mul (.mul .one .one) (.atom entry757))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry847)) (.mul (.mul .one .one) (.atom entry751))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry849)) (.mul (.mul .one .one) (.atom entry770))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry851)) (.mul (.mul .one .one) (.atom entry789))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry852)) (.mul (.mul .one .one) (.atom entry802))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry855)) (.mul (.mul .one .one) (.atom entry830))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry854)) (.mul (.mul .one .one) (.atom entry826))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry856)) (.mul (.mul .one .one) (.atom entry844))) (.nat 2)),
  (.div (.add expr5543 expr5543) (.nat 2)), expr4723,
  expr4726, expr4729,
  expr4732, expr5143]
def expr5547 : Term Entry := (.mul (.mul .one .one) (.atom entry714))
def expr5551 : Term Entry := (.mul (.mul .one .one) (.atom entry717))
def expr5555 : Term Entry := (.mul (.mul .one .one) (.atom entry721))
def expr5559 : Term Entry := (.mul (.mul .one .one) (.atom entry724))
def expr5563 : Term Entry := (.mul (.mul .one .one) (.atom entry700))
def expr5567 : Term Entry := (.mul (.mul .one .one) (.atom entry703))
def expr5571 : Term Entry := (.mul (.mul .one .one) (.atom entry707))
def expr5575 : Term Entry := (.mul (.mul .one .one) (.atom entry710))
def expr5579 : Term Entry := (.mul (.mul .one .one) (.atom entry1004))
def expr5581 : Term Entry := (.div (.add expr5579 expr5579) (.nat 2))
def expr5583 : Term Entry := (.mul (.mul .one .one) (.atom entry957))
def expr5585 : Term Entry := (.div (.add expr5583 expr5583) (.nat 2))
def baseBlocks1432 : List (Term Entry) := [
  (.div (.add expr5547 expr5547) (.nat 2)), expr4735,
  (.div (.add expr5551 expr5551) (.nat 2)), expr4738,
  (.div (.add expr5555 expr5555) (.nat 2)), expr4741,
  (.div (.add expr5559 expr5559) (.nat 2)), expr4745,
  expr4749, expr4753,
  expr4757, expr4761,
  expr5147, (.div (.add expr5563 expr5563) (.nat 2)),
  expr4765, (.div (.add expr5567 expr5567) (.nat 2)),
  expr4769, (.div (.add expr5571 expr5571) (.nat 2)),
  expr4773, (.div (.add expr5575 expr5575) (.nat 2)),
  expr4779, expr4783,
  expr5581, expr5585]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows07

/- Erdos1020General/CodeRows08.lean -/
section FileCodeRows08
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr5587 : Term Entry := (.mul (.mul .one .one) (.atom entry931))
def expr5589 : Term Entry := (.div (.add expr5587 expr5587) (.nat 2))
def expr5591 : Term Entry := (.mul (.mul .one .one) (.atom entry916))
def expr5593 : Term Entry := (.div (.add expr5591 expr5591) (.nat 2))
def expr5595 : Term Entry := (.mul (.mul .one .one) (.atom entry911))
def expr5597 : Term Entry := (.div (.add expr5595 expr5595) (.nat 2))
def expr5599 : Term Entry := (.mul (.mul .one .one) (.atom entry906))
def expr5601 : Term Entry := (.div (.add expr5599 expr5599) (.nat 2))
def expr5603 : Term Entry := (.mul (.mul .one .one) (.atom entry903))
def expr5605 : Term Entry := (.div (.add expr5603 expr5603) (.nat 2))
def expr5607 : Term Entry := (.mul (.mul .one .one) (.atom entry943))
def expr5609 : Term Entry := (.div (.add expr5607 expr5607) (.nat 2))
def expr5613 : Term Entry := (.mul (.mul .one .one) (.atom entry928))
def expr5615 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry938)) expr5613) (.nat 2))
def expr5619 : Term Entry := (.mul (.mul .one .one) (.atom entry913))
def expr5621 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry935)) expr5619) (.nat 2))
def expr5625 : Term Entry := (.mul (.mul .one .one) (.atom entry908))
def expr5627 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry933)) expr5625) (.nat 2))
def expr5629 : Term Entry := (.mul (.mul .one .one) (.atom entry936))
def expr5631 : Term Entry := (.div (.add expr5629 expr5629) (.nat 2))
def expr5633 : Term Entry := (.mul (.mul .one .one) (.atom entry979))
def expr5635 : Term Entry := (.div (.add expr5633 expr5633) (.nat 2))
def expr5639 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry964)) expr5607) (.nat 2))
def expr5643 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry961)) expr5613) (.nat 2))
def expr5647 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry959)) expr5619) (.nat 2))
def expr5651 : Term Entry := (.mul (.mul .one .one) (.atom entry940))
def expr5653 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry962)) expr5651) (.nat 2))
def expr5655 : Term Entry := (.mul (.mul .one .one) (.atom entry976))
def expr5657 : Term Entry := (.div (.add expr5655 expr5655) (.nat 2))
def expr5659 : Term Entry := (.mul (.mul .one .one) (.atom entry991))
def expr5661 : Term Entry := (.div (.add expr5659 expr5659) (.nat 2))
def expr5665 : Term Entry := (.mul (.mul .one .one) (.atom entry955))
def expr5667 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry986)) expr5665) (.nat 2))
def expr5671 : Term Entry := (.mul (.mul .one .one) (.atom entry929))
def expr5673 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry983)) expr5671) (.nat 2))
def expr5677 : Term Entry := (.mul (.mul .one .one) (.atom entry914))
def expr5679 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry981)) expr5677) (.nat 2))
def expr5685 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry984)) (.mul (.mul .one .one) (.atom entry941))) (.nat 2))
def baseBlocks1456 : List (Term Entry) := [
  expr5589, expr5589,
  expr5593, expr5597,
  expr5593, expr5597,
  expr5601, expr5605,
  expr5609, expr5615,
  expr5621, expr5627,
  expr5631, expr5635,
  expr5639, expr5643,
  expr5647, expr5653,
  expr5657, expr5661,
  expr5667, expr5673,
  expr5679, expr5685]
def expr5691 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry988)) (.mul (.mul .one .one) (.atom entry977))) (.nat 2))
def expr5693 : Term Entry := (.mul (.mul .one .one) (.atom entry989))
def expr5695 : Term Entry := (.div (.add expr5693 expr5693) (.nat 2))
def expr5697 : Term Entry := (.mul (.mul .one .one) (.atom entry899))
def expr5699 : Term Entry := (.div (.add expr5697 expr5697) (.nat 2))
def expr5701 : Term Entry := (.mul (.mul .one .one) (.atom entry894))
def expr5703 : Term Entry := (.div (.add expr5701 expr5701) (.nat 2))
def expr5705 : Term Entry := (.mul (.mul .one .one) (.atom entry891))
def expr5707 : Term Entry := (.div (.add expr5705 expr5705) (.nat 2))
def expr5709 : Term Entry := (.mul (.mul .one .one) (.atom entry889))
def expr5711 : Term Entry := (.div (.add expr5709 expr5709) (.nat 2))
def expr5713 : Term Entry := (.mul (.mul .one .one) (.atom entry892))
def expr5715 : Term Entry := (.div (.add expr5713 expr5713) (.nat 2))
def expr5717 : Term Entry := (.mul (.mul .one .one) (.atom entry896))
def expr5719 : Term Entry := (.div (.add expr5717 expr5717) (.nat 2))
def expr5721 : Term Entry := (.mul (.mul .one .one) (.atom entry897))
def expr5723 : Term Entry := (.div (.add expr5721 expr5721) (.nat 2))
def expr5725 : Term Entry := (.mul (.mul .one .one) (.atom entry1008))
def expr5727 : Term Entry := (.div (.add expr5725 expr5725) (.nat 2))
def expr5729 : Term Entry := (.mul (.mul .one .one) (.atom entry887))
def expr5731 : Term Entry := (.div (.add expr5729 expr5729) (.nat 2))
def expr5733 : Term Entry := (.mul (.mul .one .one) (.atom entry882))
def expr5735 : Term Entry := (.div (.add expr5733 expr5733) (.nat 2))
def expr5737 : Term Entry := (.mul (.mul .one .one) (.atom entry879))
def expr5739 : Term Entry := (.div (.add expr5737 expr5737) (.nat 2))
def expr5741 : Term Entry := (.mul (.mul .one .one) (.atom entry877))
def expr5743 : Term Entry := (.div (.add expr5741 expr5741) (.nat 2))
def expr5745 : Term Entry := (.mul (.mul .one .one) (.atom entry880))
def expr5747 : Term Entry := (.div (.add expr5745 expr5745) (.nat 2))
def expr5749 : Term Entry := (.mul (.mul .one .one) (.atom entry884))
def expr5751 : Term Entry := (.div (.add expr5749 expr5749) (.nat 2))
def expr5753 : Term Entry := (.mul (.mul .one .one) (.atom entry885))
def expr5755 : Term Entry := (.div (.add expr5753 expr5753) (.nat 2))
def expr5761 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1006)) (.mul (.mul .one .one) (.atom entry1007))) (.nat 2))
def expr5763 : Term Entry := (.mul (.mul .one .one) (.atom entry1005))
def expr5765 : Term Entry := (.div (.add expr5763 expr5763) (.nat 2))
def expr5773 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry957)) (.mul (.mul .one (.atom entry416)) (.atom entry957))) (.nat 2))
def expr5777 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry931)) (.mul (.mul .one (.atom entry416)) (.atom entry931))) (.nat 2))
def expr5781 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry916)) (.mul (.mul .one (.atom entry416)) (.atom entry916))) (.nat 2))
def expr5782 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry943))
def expr5783 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry943))
def baseBlocks1480 : List (Term Entry) := [
  expr5691, expr5695,
  expr5699, expr5703,
  expr5707, expr5711,
  expr5715, expr5719,
  expr5723, expr5727,
  expr5731, expr5735,
  expr5739, expr5743,
  expr5747, expr5751,
  expr5755, expr5761,
  expr5765, (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1004)) (.mul (.mul .one (.atom entry416)) (.atom entry1004))) (.nat 2)),
  expr5773, expr5777,
  expr5781, (.div (.add expr5782 expr5783) (.nat 2))]
def expr5789 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry979)) (.mul (.mul .one (.atom entry416)) (.atom entry979))) (.nat 2))
def expr5802 : Term Entry := (.mul expr1899 (.atom entry1004))
def expr5812 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry957)) (.mul (.mul .one (.atom entry1358)) (.atom entry957))) (.nat 2))
def expr5816 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry931)) (.mul (.mul .one (.atom entry1358)) (.atom entry931))) (.nat 2))
def expr5820 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry916)) (.mul (.mul .one (.atom entry1358)) (.atom entry916))) (.nat 2))
def expr5821 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry943))
def expr5822 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry943))
def expr5828 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry979)) (.mul (.mul .one (.atom entry1358)) (.atom entry979))) (.nat 2))
def expr5845 : Term Entry := (.mul expr1947 (.atom entry1004))
def expr5848 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry911))
def expr5849 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry911))
def expr5851 : Term Entry := (.div (.add expr5848 expr5849) (.nat 2))
def expr5852 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry928))
def baseBlocks1504 : List (Term Entry) := [
  expr5789, (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry991)) (.mul (.mul .one (.atom entry416)) (.atom entry991))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry899)) (.mul (.mul .one (.atom entry416)) (.atom entry899))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry887)) (.mul (.mul .one (.atom entry416)) (.atom entry887))) (.nat 2)),
  (.div (.add expr5802 expr5802) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1004)) (.mul (.mul .one (.atom entry1358)) (.atom entry1004))) (.nat 2)),
  expr5812, expr5816,
  expr5820, (.div (.add expr5821 expr5822) (.nat 2)),
  expr5828, (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry991)) (.mul (.mul .one (.atom entry1358)) (.atom entry991))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry899)) (.mul (.mul .one (.atom entry1358)) (.atom entry899))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry887)) (.mul (.mul .one (.atom entry1358)) (.atom entry887))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry1004)) (.mul expr1943 (.atom entry1004))) (.nat 2)), (.div (.add expr5845 expr5845) (.nat 2)),
  expr5773, expr5777,
  expr5781, expr5851,
  (.div (.add expr5852 (.mul (.mul .one (.atom entry416)) (.atom entry938))) (.nat 2)), (.div (.add expr5782 (.mul (.mul .one (.atom entry416)) (.atom entry964))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry955)) (.mul (.mul .one (.atom entry416)) (.atom entry986))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry894)) (.mul (.mul .one (.atom entry416)) (.atom entry894))) (.nat 2))]
def expr5880 : Term Entry := (.div (.add (.mul expr1899 (.atom entry931)) (.mul expr1899 (.atom entry931))) (.nat 2))
def expr5881 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry911))
def expr5882 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry911))
def expr5884 : Term Entry := (.div (.add expr5881 expr5882) (.nat 2))
def expr5885 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry928))
def expr5912 : Term Entry := (.div (.add (.mul expr1941 (.atom entry931)) (.mul expr1943 (.atom entry931))) (.nat 2))
def expr5915 : Term Entry := (.div (.add (.mul expr1947 (.atom entry931)) (.mul expr1947 (.atom entry931))) (.nat 2))
def baseBlocks1528 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry882)) (.mul (.mul .one (.atom entry416)) (.atom entry882))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry957)) (.mul expr1899 (.atom entry957))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry957)) (.mul expr1941 (.atom entry957))) (.nat 2)), expr5880,
  expr5812, expr5816,
  expr5820, expr5884,
  (.div (.add expr5885 (.mul (.mul .one (.atom entry1358)) (.atom entry938))) (.nat 2)), (.div (.add expr5821 (.mul (.mul .one (.atom entry1358)) (.atom entry964))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry955)) (.mul (.mul .one (.atom entry1358)) (.atom entry986))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry894)) (.mul (.mul .one (.atom entry1358)) (.atom entry894))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry882)) (.mul (.mul .one (.atom entry1358)) (.atom entry882))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry957)) (.mul expr1943 (.atom entry957))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry957)) (.mul expr1947 (.atom entry957))) (.nat 2)), expr5912,
  expr5915, expr5789,
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry964)) expr5783) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry961)) (.mul (.mul .one (.atom entry416)) (.atom entry928))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry959)) (.mul (.mul .one (.atom entry416)) (.atom entry913))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry962)) (.mul (.mul .one (.atom entry416)) (.atom entry940))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry976)) (.mul (.mul .one (.atom entry416)) (.atom entry976))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry977)) (.mul (.mul .one (.atom entry416)) (.atom entry988))) (.nat 2))]
def baseBlocks1552 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry896)) (.mul (.mul .one (.atom entry416)) (.atom entry896))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry884)) (.mul (.mul .one (.atom entry416)) (.atom entry884))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry979)) (.mul expr1899 (.atom entry979))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry979)) (.mul expr1941 (.atom entry979))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry964)) (.mul expr1899 (.atom entry943))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry964)) (.mul expr1941 (.atom entry943))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry976)) (.mul expr1899 (.atom entry976))) (.nat 2)), expr5828,
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry964)) expr5822) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry961)) (.mul (.mul .one (.atom entry1358)) (.atom entry928))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry959)) (.mul (.mul .one (.atom entry1358)) (.atom entry913))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry962)) (.mul (.mul .one (.atom entry1358)) (.atom entry940))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry976)) (.mul (.mul .one (.atom entry1358)) (.atom entry976))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry977)) (.mul (.mul .one (.atom entry1358)) (.atom entry988))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry896)) (.mul (.mul .one (.atom entry1358)) (.atom entry896))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry884)) (.mul (.mul .one (.atom entry1358)) (.atom entry884))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry979)) (.mul expr1943 (.atom entry979))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry979)) (.mul expr1947 (.atom entry979))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry964)) (.mul expr1943 (.atom entry943))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry964)) (.mul expr1947 (.atom entry943))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry976)) (.mul expr1943 (.atom entry976))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry976)) (.mul expr1947 (.atom entry976))) (.nat 2)),
  expr5777, expr5781]
def expr6016 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry906))
def expr6017 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry906))
def expr6059 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry906))
def expr6060 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry906))
def baseBlocks1576 : List (Term Entry) := [
  expr5851, (.div (.add expr6016 expr6017) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry913)) (.mul (.mul .one (.atom entry416)) (.atom entry935))) (.nat 2)), (.div (.add expr5852 (.mul (.mul .one (.atom entry416)) (.atom entry961))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry929)) (.mul (.mul .one (.atom entry416)) (.atom entry983))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry891)) (.mul (.mul .one (.atom entry416)) (.atom entry891))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry879)) (.mul (.mul .one (.atom entry416)) (.atom entry879))) (.nat 2)), expr5880,
  (.div (.add (.mul expr1943 (.atom entry931)) (.mul expr1941 (.atom entry931))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry916)) (.mul expr1899 (.atom entry916))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry916)) (.mul expr1941 (.atom entry916))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry928)) (.mul expr1899 (.atom entry961))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry928)) (.mul expr1941 (.atom entry961))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry911)) (.mul expr1899 (.atom entry911))) (.nat 2)),
  expr5816, expr5820,
  expr5884, (.div (.add expr6059 expr6060) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry913)) (.mul (.mul .one (.atom entry1358)) (.atom entry935))) (.nat 2)), (.div (.add expr5885 (.mul (.mul .one (.atom entry1358)) (.atom entry961))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry929)) (.mul (.mul .one (.atom entry1358)) (.atom entry983))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry891)) (.mul (.mul .one (.atom entry1358)) (.atom entry891))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry879)) (.mul (.mul .one (.atom entry1358)) (.atom entry879))) (.nat 2)), expr5912]
def expr6103 : Term Entry := (.mul (.mul .one .one) (.atom entry901))
def expr6105 : Term Entry := (.div (.add expr6103 expr6103) (.nat 2))
def expr6107 : Term Entry := (.mul (.mul .one .one) (.atom entry904))
def expr6109 : Term Entry := (.mul (.mul .one .one) (.atom entry932))
def expr6113 : Term Entry := (.mul (.mul .one .one) (.atom entry958))
def expr6117 : Term Entry := (.mul (.mul .one .one) (.atom entry909))
def expr6119 : Term Entry := (.mul (.mul .one .one) (.atom entry980))
def expr6123 : Term Entry := (.mul (.mul .one .one) (.atom entry888))
def expr6125 : Term Entry := (.div (.add expr6123 expr6123) (.nat 2))
def expr6127 : Term Entry := (.mul (.mul .one .one) (.atom entry876))
def expr6129 : Term Entry := (.div (.add expr6127 expr6127) (.nat 2))
def baseBlocks1600 : List (Term Entry) := [
  expr5915, (.div (.add (.mul expr1941 (.atom entry916)) (.mul expr1943 (.atom entry916))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry916)) (.mul expr1947 (.atom entry916))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry928)) (.mul expr1943 (.atom entry961))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry928)) (.mul expr1947 (.atom entry961))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry911)) (.mul expr1943 (.atom entry911))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry911)) (.mul expr1947 (.atom entry911))) (.nat 2)), expr5597,
  expr5601, expr5605,
  expr6105, (.div (.add expr6107 expr6109) (.nat 2)),
  (.div (.add expr5625 expr6113) (.nat 2)), (.div (.add expr6117 expr6119) (.nat 2)),
  expr6125, expr6129,
  (.div (.add expr5849 expr5848) (.nat 2)), (.div (.add expr5882 expr5881) (.nat 2)),
  (.div (.add expr6017 expr6016) (.nat 2)), (.div (.add expr6060 expr6059) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry908)) (.mul (.mul (.atom entry416) .one) (.atom entry958))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry908)) (.mul (.mul (.atom entry1358) .one) (.atom entry958))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry903)) (.mul (.mul (.atom entry416) .one) (.atom entry903))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry903)) (.mul (.mul (.atom entry1358) .one) (.atom entry903))) (.nat 2))]
def expr6155 : Term Entry := (.mul (.mul .one .one) (.atom entry900))
def expr6157 : Term Entry := (.div (.add expr6155 expr6155) (.nat 2))
def expr6230 : Term Entry := (.mul expr2339 (.atom entry1004))
def baseBlocks1624 : List (Term Entry) := [
  expr6157, (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1004)) (.mul (.mul .one (.atom entry1341)) (.atom entry1004))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry957)) (.mul (.mul .one (.atom entry1341)) (.atom entry957))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry931)) (.mul (.mul .one (.atom entry1341)) (.atom entry931))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry916)) (.mul (.mul .one (.atom entry1341)) (.atom entry916))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry943)) (.mul (.mul .one (.atom entry1341)) (.atom entry943))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry979)) (.mul (.mul .one (.atom entry1341)) (.atom entry979))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry991)) (.mul (.mul .one (.atom entry1341)) (.atom entry991))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry899)) (.mul (.mul .one (.atom entry1341)) (.atom entry899))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry887)) (.mul (.mul .one (.atom entry1341)) (.atom entry887))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry1004)) (.mul expr2301 (.atom entry1004))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry1004)) (.mul expr2307 (.atom entry1004))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry957)) (.mul expr2301 (.atom entry957))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry957)) (.mul expr2307 (.atom entry957))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry979)) (.mul expr2301 (.atom entry979))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry979)) (.mul expr2307 (.atom entry979))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry931)) (.mul expr2301 (.atom entry931))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry931)) (.mul expr2307 (.atom entry931))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry911)) (.mul (.mul .one (.atom entry1341)) (.atom entry911))) (.nat 2)), (.div (.add expr6230 expr6230) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1004)) (.mul (.mul .one (.atom entry1342)) (.atom entry1004))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry957)) (.mul (.mul .one (.atom entry1342)) (.atom entry957))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry931)) (.mul (.mul .one (.atom entry1342)) (.atom entry931))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry916)) (.mul (.mul .one (.atom entry1342)) (.atom entry916))) (.nat 2))]
def expr6309 : Term Entry := (.mul expr2427 (.atom entry1004))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows08

/- Erdos1020General/CodeRows09.lean -/
section FileCodeRows09
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def baseBlocks1648 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry943)) (.mul (.mul .one (.atom entry1342)) (.atom entry943))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry979)) (.mul (.mul .one (.atom entry1342)) (.atom entry979))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry991)) (.mul (.mul .one (.atom entry1342)) (.atom entry991))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry899)) (.mul (.mul .one (.atom entry1342)) (.atom entry899))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry887)) (.mul (.mul .one (.atom entry1342)) (.atom entry887))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry1004)) (.mul expr2383 (.atom entry1004))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry1004)) (.mul expr2389 (.atom entry1004))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry957)) (.mul expr2383 (.atom entry957))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry957)) (.mul expr2389 (.atom entry957))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry979)) (.mul expr2383 (.atom entry979))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry979)) (.mul expr2389 (.atom entry979))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry931)) (.mul expr2383 (.atom entry931))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry931)) (.mul expr2389 (.atom entry931))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry911)) (.mul (.mul .one (.atom entry1342)) (.atom entry911))) (.nat 2)),
  (.div (.add (.mul expr2421 (.atom entry1004)) (.mul expr2423 (.atom entry1004))) (.nat 2)), (.div (.add expr6309 expr6309) (.nat 2)),
  expr5581, expr5585,
  expr5589, expr5589,
  expr5593, expr5597,
  expr5593, expr5597]
def expr6333 : Term Entry := (.mul (.mul .one .one) (.atom entry919))
def baseBlocks1672 : List (Term Entry) := [
  expr5601, expr5605,
  expr5597, expr5601,
  expr5605, expr6105,
  expr6157, (.div (.add expr5613 expr5613) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry923)) expr5619) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry920)) expr5625) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry918)) expr6107) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry917)) (.mul (.mul .one .one) (.atom entry902))) (.nat 2)),
  (.div (.add expr6333 expr6333) (.nat 2)), expr5609,
  expr5615, expr5621,
  expr5627, (.div (.add expr6109 expr6107) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry934)) (.mul (.mul .one .one) (.atom entry921))) (.nat 2)), expr5631,
  (.div (.add expr5665 expr5665) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry950)) expr5671) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry947)) expr5677) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry945)) expr6117) (.nat 2))]
def expr6377 : Term Entry := (.mul (.mul .one .one) (.atom entry949))
def expr6385 : Term Entry := (.mul (.mul .one .one) (.atom entry925))
def expr6433 : Term Entry := (.mul (.mul .one .one) (.atom entry973))
def expr6437 : Term Entry := (.mul (.mul .one .one) (.atom entry972))
def baseBlocks1696 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one .one) (.atom entry944)) (.mul (.mul .one .one) (.atom entry905))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry946)) (.mul (.mul .one .one) (.atom entry922))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry948)) (.mul (.mul .one .one) (.atom entry937))) (.nat 2)), (.div (.add expr6377 expr6377) (.nat 2)),
  expr5635, expr5639,
  expr5643, expr5647,
  (.div (.add expr6113 expr5625) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry960)) expr6385) (.nat 2)),
  expr5653, (.div (.add (.mul (.mul .one .one) (.atom entry963)) (.mul (.mul .one .one) (.atom entry952))) (.nat 2)),
  expr5657, expr5657,
  (.div (.add (.mul (.mul .one .one) (.atom entry971)) expr5651) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry968)) expr6385) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry966)) (.mul (.mul .one .one) (.atom entry912))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry965)) (.mul (.mul .one .one) (.atom entry907))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry967)) (.mul (.mul .one .one) (.atom entry924))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry969)) (.mul (.mul .one .one) (.atom entry939))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry970)) (.mul (.mul .one .one) (.atom entry951))) (.nat 2)), (.div (.add expr6433 expr6433) (.nat 2)),
  (.div (.add expr6437 expr6437) (.nat 2)), expr5661]
def expr6461 : Term Entry := (.mul (.mul .one .one) (.atom entry1003))
def expr6525 : Term Entry := (.mul (.mul .one .one) (.atom entry1002))
def baseBlocks1720 : List (Term Entry) := [
  expr5667, expr5673,
  expr5679, (.div (.add expr6119 expr6117) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry982)) (.mul (.mul .one .one) (.atom entry926))) (.nat 2)), expr5685,
  (.div (.add (.mul (.mul .one .one) (.atom entry985)) (.mul (.mul .one .one) (.atom entry953))) (.nat 2)), expr5691,
  (.div (.add (.mul (.mul .one .one) (.atom entry987)) (.mul (.mul .one .one) (.atom entry974))) (.nat 2)), expr5695,
  (.div (.add expr6461 expr6461) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry998)) (.mul (.mul .one .one) (.atom entry956))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry995)) (.mul (.mul .one .one) (.atom entry930))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry993)) (.mul (.mul .one .one) (.atom entry915))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry992)) (.mul (.mul .one .one) (.atom entry910))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry994)) (.mul (.mul .one .one) (.atom entry927))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry996)) (.mul (.mul .one .one) (.atom entry942))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry997)) (.mul (.mul .one .one) (.atom entry954))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1000)) (.mul (.mul .one .one) (.atom entry978))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry999)) (.mul (.mul .one .one) (.atom entry975))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1001)) (.mul (.mul .one .one) (.atom entry990))) (.nat 2)), (.div (.add expr6525 expr6525) (.nat 2)),
  expr5699, expr5703]
def expr6529 : Term Entry := (.mul (.mul .one .one) (.atom entry890))
def expr6533 : Term Entry := (.mul (.mul .one .one) (.atom entry893))
def expr6537 : Term Entry := (.mul (.mul .one .one) (.atom entry895))
def expr6541 : Term Entry := (.mul (.mul .one .one) (.atom entry898))
def expr6545 : Term Entry := (.mul (.mul .one .one) (.atom entry878))
def expr6549 : Term Entry := (.mul (.mul .one .one) (.atom entry881))
def expr6553 : Term Entry := (.mul (.mul .one .one) (.atom entry883))
def expr6557 : Term Entry := (.mul (.mul .one .one) (.atom entry886))
def baseBlocks1744 : List (Term Entry) := [
  expr5707, expr5711,
  expr6125, (.div (.add expr6529 expr6529) (.nat 2)),
  expr5715, (.div (.add expr6533 expr6533) (.nat 2)),
  expr5719, (.div (.add expr6537 expr6537) (.nat 2)),
  expr5723, (.div (.add expr6541 expr6541) (.nat 2)),
  expr5727, expr5731,
  expr5735, expr5739,
  expr5743, expr6129,
  (.div (.add expr6545 expr6545) (.nat 2)), expr5747,
  (.div (.add expr6549 expr6549) (.nat 2)), expr5751,
  (.div (.add expr6553 expr6553) (.nat 2)), expr5755,
  (.div (.add expr6557 expr6557) (.nat 2)), expr5761]
def expr6568 : Term Entry := (.mul expr1899 (.atom entry1181))
def expr6575 : Term Entry := (.mul expr1947 (.atom entry1181))
def expr6580 : Term Entry := (.sub (.sub .one (.arg (.name .Fm))) expr212)
def expr6583 : Term Entry := (.add (.mul expr6580 expr1701) (.mul (.arg (.name .rho)) expr1824))
def expr6588 : Term Entry := (.add (.mul expr6580 expr1704) (.mul (.arg (.name .rho)) expr1828))
def baseBlocks1768 : List (Term Entry) := [
  expr5765, expr1802,
  expr1805, expr1808,
  expr1817, (.div (.add (.mul (.mul .one .one) (.atom entry1176)) expr1812) (.nat 2)),
  expr2658, expr1808,
  expr1811, (.div (.add expr2648 (.mul (.mul .one .one) (.atom entry1175))) (.nat 2)),
  expr2228, expr1894,
  expr1969, expr2045,
  expr2137, (.div (.add expr6568 expr6568) (.nat 2)),
  expr1936, expr2002,
  expr2094, expr2180,
  (.div (.add (.mul expr1941 (.atom entry1181)) (.mul expr1943 (.atom entry1181))) (.nat 2)), (.div (.add expr6575 expr6575) (.nat 2)),
  (.div (.add expr6583 expr6583) (.nat 2)), (.div (.add expr6588 expr6588) (.nat 2))]
def expr6593 : Term Entry := (.add (.mul expr6580 expr1707) (.mul (.arg (.name .rho)) expr1832))
def expr6595 : Term Entry := (.div (.add expr6593 expr6593) (.nat 2))
def expr6598 : Term Entry := (.add (.mul expr6580 expr1748) (.mul (.arg (.name .rho)) expr1844))
def expr6613 : Term Entry := (.add (.mul expr6580 expr1767) (.mul (.arg (.name .rho)) expr2672))
def expr6618 : Term Entry := (.add (.mul expr6580 expr1710) (.mul (.arg (.name .rho)) expr1836))
def expr6633 : Term Entry := (.add (.mul expr6580 expr1713) (.mul (.arg (.name .rho)) expr2230))
def expr6671 : Term Entry := (.add (.mul expr6580 expr1900) (.mul (.arg (.name .rho)) (.mul expr1899 (.atom entry1167))))
def expr6719 : Term Entry := (.add (.mul expr6580 expr1948) (.mul (.arg (.name .rho)) (.mul expr1947 (.atom entry1167))))
def baseBlocks1792 : List (Term Entry) := [
  expr6595, (.div (.add expr6598 expr6598) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr1751) (.mul (.arg (.name .rho)) (.mul (.mul .one .one) (.atom entry1162)))) (.add (.mul expr6580 expr1724) (.mul (.arg (.name .rho)) expr1840))) (.nat 2)), (.div (.add expr6613 expr6613) (.nat 2)),
  expr6595, (.div (.add expr6618 expr6618) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr1729) (.mul (.arg (.name .rho)) expr2664)) (.add (.mul expr6580 expr1754) (.mul (.arg (.name .rho)) (.mul (.mul .one .one) (.atom entry1161))))) (.nat 2)), (.div (.add expr6633 expr6633) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr1862) (.mul (.arg (.name .rho)) expr1895)) (.add (.mul expr6580 expr1864) (.mul (.arg (.name .rho)) expr1896))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr1867) (.mul (.arg (.name .rho)) expr1970)) (.add (.mul expr6580 expr1868) (.mul (.arg (.name .rho)) expr1971))) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr1883) (.mul (.arg (.name .rho)) expr2046)) (.add (.mul expr6580 expr1884) (.mul (.arg (.name .rho)) expr2047))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr1871) (.mul (.arg (.name .rho)) expr2138)) (.add (.mul expr6580 expr1872) (.mul (.arg (.name .rho)) expr2139))) (.nat 2)),
  (.div (.add expr6671 expr6671) (.nat 2)), (.div (.add (.add (.mul expr6580 expr1904) (.mul (.arg (.name .rho)) expr1937)) (.add (.mul expr6580 expr1906) (.mul (.arg (.name .rho)) expr1938))) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr1909) (.mul (.arg (.name .rho)) expr2003)) (.add (.mul expr6580 expr1910) (.mul (.arg (.name .rho)) expr2004))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr1925) (.mul (.arg (.name .rho)) expr2095)) (.add (.mul expr6580 expr1926) (.mul (.arg (.name .rho)) expr2096))) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr1913) (.mul (.arg (.name .rho)) expr2181)) (.add (.mul expr6580 expr1914) (.mul (.arg (.name .rho)) expr2182))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr1942) (.mul (.arg (.name .rho)) (.mul expr1941 (.atom entry1167)))) (.add (.mul expr6580 expr1944) (.mul (.arg (.name .rho)) (.mul expr1943 (.atom entry1167))))) (.nat 2)),
  (.div (.add expr6719 expr6719) (.nat 2)), expr2780,
  expr2784, expr2788,
  expr2800, (.div (.add (.mul (.mul .one .one) (.atom entry1039)) expr2794) (.nat 2))]
def expr6730 : Term Entry := (.mul expr1899 (.atom entry1044))
def expr6737 : Term Entry := (.mul expr1947 (.atom entry1044))
def expr6742 : Term Entry := (.add (.mul expr6580 expr2679) (.mul (.arg (.name .rho)) expr2809))
def expr6747 : Term Entry := (.add (.mul expr6580 expr2682) (.mul (.arg (.name .rho)) expr2813))
def expr6752 : Term Entry := (.add (.mul expr6580 expr2685) (.mul (.arg (.name .rho)) expr2817))
def expr6754 : Term Entry := (.div (.add expr6752 expr6752) (.nat 2))
def expr6757 : Term Entry := (.add (.mul expr6580 expr2726) (.mul (.arg (.name .rho)) expr2829))
def expr6772 : Term Entry := (.add (.mul expr6580 expr2745) (.mul (.arg (.name .rho)) expr3633))
def expr6777 : Term Entry := (.add (.mul expr6580 expr2688) (.mul (.arg (.name .rho)) expr2821))
def baseBlocks1816 : List (Term Entry) := [
  expr3619, expr2788,
  expr2792, (.div (.add expr3609 (.mul (.mul .one .one) (.atom entry1038))) (.nat 2)),
  expr3205, expr2877,
  expr2946, expr3022,
  expr3114, (.div (.add expr6730 expr6730) (.nat 2)),
  expr2916, expr2979,
  expr3071, expr3157,
  (.div (.add (.mul expr1941 (.atom entry1044)) (.mul expr1943 (.atom entry1044))) (.nat 2)), (.div (.add expr6737 expr6737) (.nat 2)),
  (.div (.add expr6742 expr6742) (.nat 2)), (.div (.add expr6747 expr6747) (.nat 2)),
  expr6754, (.div (.add expr6757 expr6757) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr2729) (.mul (.arg (.name .rho)) (.mul (.mul .one .one) (.atom entry1025)))) (.add (.mul expr6580 expr2702) (.mul (.arg (.name .rho)) expr2825))) (.nat 2)), (.div (.add expr6772 expr6772) (.nat 2)),
  expr6754, (.div (.add expr6777 expr6777) (.nat 2))]
def expr6792 : Term Entry := (.add (.mul expr6580 expr2691) (.mul (.arg (.name .rho)) expr3207))
def expr6830 : Term Entry := (.add (.mul expr6580 expr2882) (.mul (.arg (.name .rho)) (.mul expr1899 (.atom entry1030))))
def expr6878 : Term Entry := (.add (.mul expr6580 expr2925) (.mul (.arg (.name .rho)) (.mul expr1947 (.atom entry1030))))
def expr6883 : Term Entry := (.mul expr220 (.sub (.sub .one (.arg (.name .B))) expr212))
def expr6888 : Term Entry := (.sub expr4721 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4622) (.mul (.div .one (.arg (.name .m))) expr4747))))
def expr6895 : Term Entry := (.sub expr4724 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4625) (.mul (.div .one (.arg (.name .m))) expr4751))))
def expr6902 : Term Entry := (.sub expr4727 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4628) (.mul (.div .one (.arg (.name .m))) expr4755))))
def expr6904 : Term Entry := (.div (.add expr6902 expr6902) (.nat 2))
def expr6909 : Term Entry := (.sub expr4736 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4668) (.mul (.div .one (.arg (.name .m))) expr4767))))
def expr6931 : Term Entry := (.sub expr5555 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4687) (.mul (.div .one (.arg (.name .m))) expr5571))))
def expr6938 : Term Entry := (.sub expr4730 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4631) (.mul (.div .one (.arg (.name .m))) expr4759))))
def expr6961 : Term Entry := (.sub expr5141 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4634) (.mul (.div .one (.arg (.name .m))) expr5145))))
def baseBlocks1840 : List (Term Entry) := [
  (.div (.add (.add (.mul expr6580 expr2707) (.mul (.arg (.name .rho)) expr3625)) (.add (.mul expr6580 expr2732) (.mul (.arg (.name .rho)) (.mul (.mul .one .one) (.atom entry1024))))) (.nat 2)), (.div (.add expr6792 expr6792) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr2846) (.mul (.arg (.name .rho)) expr2878)) (.add (.mul expr6580 expr2847) (.mul (.arg (.name .rho)) expr2879))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr2850) (.mul (.arg (.name .rho)) expr2947)) (.add (.mul expr6580 expr2851) (.mul (.arg (.name .rho)) expr2948))) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr2866) (.mul (.arg (.name .rho)) expr3023)) (.add (.mul expr6580 expr2867) (.mul (.arg (.name .rho)) expr3024))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr2854) (.mul (.arg (.name .rho)) expr3115)) (.add (.mul expr6580 expr2855) (.mul (.arg (.name .rho)) expr3116))) (.nat 2)),
  (.div (.add expr6830 expr6830) (.nat 2)), (.div (.add (.add (.mul expr6580 expr2885) (.mul (.arg (.name .rho)) expr2917)) (.add (.mul expr6580 expr2886) (.mul (.arg (.name .rho)) expr2918))) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr2889) (.mul (.arg (.name .rho)) expr2980)) (.add (.mul expr6580 expr2890) (.mul (.arg (.name .rho)) expr2981))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr2905) (.mul (.arg (.name .rho)) expr3072)) (.add (.mul expr6580 expr2906) (.mul (.arg (.name .rho)) expr3073))) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr2893) (.mul (.arg (.name .rho)) expr3158)) (.add (.mul expr6580 expr2894) (.mul (.arg (.name .rho)) expr3159))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr2921) (.mul (.arg (.name .rho)) (.mul expr1941 (.atom entry1030)))) (.add (.mul expr6580 expr2922) (.mul (.arg (.name .rho)) (.mul expr1943 (.atom entry1030))))) (.nat 2)),
  (.div (.add expr6878 expr6878) (.nat 2)), (.div (.add expr6888 expr6888) (.nat 2)),
  (.div (.add expr6895 expr6895) (.nat 2)), expr6904,
  (.div (.add expr6909 expr6909) (.nat 2)), (.div (.add (.sub (.mul (.mul .one .one) (.atom entry720)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4671) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one .one) (.atom entry706)))))) (.sub expr4733 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4645) (.mul (.div .one (.arg (.name .m))) expr4763))))) (.nat 2)),
  (.div (.add expr6931 expr6931) (.nat 2)), expr6904,
  (.div (.add expr6938 expr6938) (.nat 2)), (.div (.add (.sub expr5547 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4649) (.mul (.div .one (.arg (.name .m))) expr5563)))) (.sub (.mul (.mul .one .one) (.atom entry719)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4674) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one .one) (.atom entry705))))))) (.nat 2)),
  (.div (.add expr6961 expr6961) (.nat 2)), (.div (.add (.sub expr4812 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4784) (.mul (.div .one (.arg (.name .m))) expr4816)))) (.sub expr4813 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4785) (.mul (.div .one (.arg (.name .m))) expr4817))))) (.nat 2))]
def expr7018 : Term Entry := (.sub (.mul expr1899 (.atom entry725)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1899 (.atom entry863))) (.mul (.div .one (.arg (.name .m))) (.mul expr1899 (.atom entry711))))))
def expr7083 : Term Entry := (.add (.sub (.mul expr1941 (.atom entry725)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1941 (.atom entry863))) (.mul (.div .one (.arg (.name .m))) (.mul expr1941 (.atom entry711)))))) (.sub (.mul expr1943 (.atom entry725)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1943 (.atom entry863))) (.mul (.div .one (.arg (.name .m))) (.mul expr1943 (.atom entry711)))))))
def expr7091 : Term Entry := (.sub (.mul expr1947 (.atom entry725)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1947 (.atom entry863))) (.mul (.div .one (.arg (.name .m))) (.mul expr1947 (.atom entry711))))))
def expr7095 : Term Entry := (.sub (.atom entry1239) (.add expr782 .zero))
def expr7100 : Term Entry := (.sub (.atom entry1213) (.add expr62 (.add expr875 .zero)))
def expr7104 : Term Entry := (.add expr126 (.add expr1003 .zero))
def expr7107 : Term Entry := (.sub (.atom entry1198) (.add expr107 (.add expr126 expr7104)))
def expr7109 : Term Entry := (.div (.add expr7107 expr7107) (.nat 2))
def expr7110 : Term Entry := (.sub (.atom entry1261) (.add expr875 .zero))
def expr7113 : Term Entry := (.sub (.atom entry1246) expr7104)
def expr7115 : Term Entry := (.div (.add expr7113 expr7113) (.nat 2))
def expr7116 : Term Entry := (.sub (.atom entry1273) (.add expr1003 .zero))
def expr7117 : Term Entry := (.add expr176 (.add expr1003 .zero))
def expr7119 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub expr7117 expr7104))
def expr7123 : Term Entry := (.sub (.atom entry1225) expr7117)
def expr7130 : Term Entry := (.add (.div (.sub (.mul (.div (.atom entry1342) expr13) (.atom entry863)) (.atom entry858)) (.arg (.name .m))) .zero)
def expr7133 : Term Entry := (.add expr1418 (.add expr1218 (.add expr1030 expr7130)))
def expr7144 : Term Entry := (.sub (.atom entry1258) (.add expr1218 expr7130))
def expr7156 : Term Entry := (.add (.div (.sub (.mul (.div (.atom entry1343) expr13) (.atom entry863)) (.atom entry859)) (.arg (.name .m))) .zero)
def expr7160 : Term Entry := (.sub (.atom entry1222) (.add (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry827)) (.atom entry787)) (.arg (.name .m))) (.add expr1245 (.add expr1245 expr7156))))
def expr7164 : Term Entry := (.add expr922 (.add expr1030 (.add expr1030 expr7130)))
def expr7169 : Term Entry := (.sub (.atom entry1193) (.add expr1329 (.add expr922 (.add expr922 (.add expr1030 expr7164)))))
def expr7172 : Term Entry := (.sub (.atom entry1243) expr7164)
def expr7174 : Term Entry := (.div (.add expr7172 expr7172) (.nat 2))
def expr7180 : Term Entry := (.div (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry791)) (.atom entry813)) (.arg (.name .m)))
def expr7183 : Term Entry := (.div (.sub (.mul (.div (.atom entry1342) expr13) (.atom entry808)) (.atom entry853)) (.arg (.name .m)))
def expr7185 : Term Entry := (.add expr7180 (.add expr7183 (.add expr1245 expr7156)))
def expr7196 : Term Entry := (.div (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry815)) (.atom entry822)) (.arg (.name .m)))
def expr7199 : Term Entry := (.add expr1057 (.add expr7183 (.add expr7183 expr7156)))
def expr7203 : Term Entry := (.add (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry812)) (.atom entry781)) (.arg (.name .m))) (.add expr7196 (.add expr7196 (.add expr1245 expr7199))))
def baseBlocks1864 : List (Term Entry) := [
  (.div (.add (.sub expr4881 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4788) (.mul (.div .one (.arg (.name .m))) expr4885)))) (.sub expr4882 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4789) (.mul (.div .one (.arg (.name .m))) expr4886))))) (.nat 2)), (.div (.add (.sub expr4957 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4804) (.mul (.div .one (.arg (.name .m))) expr4961)))) (.sub expr4958 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4805) (.mul (.div .one (.arg (.name .m))) expr4962))))) (.nat 2)),
  (.div (.add (.sub expr5049 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4792) (.mul (.div .one (.arg (.name .m))) expr5053)))) (.sub expr5050 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4793) (.mul (.div .one (.arg (.name .m))) expr5054))))) (.nat 2)), (.div (.add expr7018 expr7018) (.nat 2)),
  (.div (.add (.sub expr4851 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4823) (.mul (.div .one (.arg (.name .m))) expr4855)))) (.sub expr4852 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4824) (.mul (.div .one (.arg (.name .m))) expr4856))))) (.nat 2)), (.div (.add (.sub expr4914 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4827) (.mul (.div .one (.arg (.name .m))) expr4918)))) (.sub expr4915 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4828) (.mul (.div .one (.arg (.name .m))) expr4919))))) (.nat 2)),
  (.div (.add (.sub expr5006 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4843) (.mul (.div .one (.arg (.name .m))) expr5010)))) (.sub expr5007 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4844) (.mul (.div .one (.arg (.name .m))) expr5011))))) (.nat 2)), (.div (.add (.sub expr5092 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4831) (.mul (.div .one (.arg (.name .m))) expr5096)))) (.sub expr5093 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4832) (.mul (.div .one (.arg (.name .m))) expr5097))))) (.nat 2)),
  (.div expr7083 (.nat 2)), (.div (.add expr7091 expr7091) (.nat 2)),
  (.div (.add expr7095 expr7095) (.nat 2)), (.div (.add expr7100 expr7100) (.nat 2)),
  expr7109, (.div (.add expr7110 expr7110) (.nat 2)),
  expr7115, (.div (.add (.add expr7116 expr7119) (.add expr7116 expr7119)) (.nat 2)),
  (.div (.add expr7123 expr7123) (.nat 2)), (.div (.add (.sub (.atom entry1220) expr7133) (.sub (.atom entry1210) (.add (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry791)) (.atom entry771)) (.arg (.name .m))) (.add expr1030 (.add expr1218 expr7130))))) (.nat 2)),
  (.div (.add expr7144 expr7144) (.nat 2)), (.div (.add expr7160 expr7160) (.nat 2)),
  expr7109, (.div (.add expr7169 expr7169) (.nat 2)),
  expr7174, (.div (.add (.sub (.atom entry1195) (.add (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry771)) (.atom entry755)) (.arg (.name .m))) (.add expr1057 (.add expr7180 (.add expr7183 expr7185))))) (.sub (.atom entry1217) expr7203)) (.nat 2))]
def expr7212 : Term Entry := (.div (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry759)) (.atom entry810)) (.arg (.name .m)))
def expr7216 : Term Entry := (.add expr7212 (.add expr1057 (.add expr1057 (.add expr7183 expr7199))))
def expr7225 : Term Entry := (.sub (.atom entry1188) (.add (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry752)) (.atom entry747)) (.arg (.name .m))) (.add expr7212 (.add expr7212 (.add expr1057 (.add expr7212 (.add expr1057 (.add expr1057 (.add expr7183 expr7216)))))))))
def expr7228 : Term Entry := (.sub (.atom entry1268) (.add expr1030 expr7130))
def expr7230 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub expr7133 expr7164))
def expr7240 : Term Entry := (.sub (.atom entry1241) expr7216)
def expr7243 : Term Entry := (.sub (.atom entry1265) expr7199)
def expr7245 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub expr7203 expr7216))
def expr7250 : Term Entry := (.sub expr7116 (.mul (.nat 3) expr7119))
def expr7254 : Term Entry := (.sub expr7228 (.mul (.nat 3) expr7230))
def expr7258 : Term Entry := (.sub expr7243 (.mul (.nat 3) expr7245))
def expr7264 : Term Entry := (.add (.sub (.mul expr263 expr7095) (.mul (.arg (.name .Cu)) expr7110)) expr7119)
def expr7270 : Term Entry := (.add (.sub (.mul expr263 expr7100) (.mul (.arg (.name .Cu)) expr7113)) expr7230)

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows09
