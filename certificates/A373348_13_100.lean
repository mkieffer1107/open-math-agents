import A373348FiniteTools

namespace SemiprimeBounds

set_option maxRecDepth 100000

set_option maxHeartbeats 2000000

theorem excluded_13 {q : ℕ} (hq : q.Prime) (hpq : 13 < q) : ¬ Window 13 q := by
  intro hw
  have lo : W 13 9999999999996 < 10^(13*9999999999996-1) :=
    lower_fixed (p:=13) (q:=9999999999996) (d:=4) (n:=17) (k:=4) (t:=624999999999) (S:=2787593149816327892691964784081045188247552)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(13*10000000000000) ≤ W 13 10000000000000 :=
    upper_fixed (p:=13) (q:=10000000000000) (d:=0) (n:=1) (k:=1) (t:=5000000000000) (S:=2787593149816327892691964784081045188247552)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 13) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=7) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=3) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_17 {q : ℕ} (hq : q.Prime) (hpq : 17 < q) : ¬ Window 17 q := by
  intro hw
  have lo : W 17 99999999999999991 < 10^(17*99999999999999991-1) :=
    lower_fixed (p:=17) (q:=99999999999999991) (d:=9) (n:=129) (k:=7) (t:=781249999999999) (S:=5846006549323611672814739330865132078623730171904)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(17*99999999999999994) ≤ W 17 99999999999999994 :=
    upper_fixed (p:=17) (q:=99999999999999994) (d:=6) (n:=255) (k:=8) (t:=390625000000000) (S:=5846006549323611672814739330865132078623730171904)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 17) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=3) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_19 {q : ℕ} (hq : q.Prime) (hpq : 19 < q) : ¬ Window 19 q := by
  intro hw
  have lo : W 19 9999999999999999988 < 10^(19*9999999999999999988-1) :=
    lower_fixed (p:=19) (q:=9999999999999999988) (d:=12) (n:=257) (k:=8) (t:=39062499999999999) (S:=11972621413014756705924586149611790497021399392059392)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(19*9999999999999999991) ≤ W 19 9999999999999999991 :=
    upper_fixed (p:=19) (q:=9999999999999999991) (d:=9) (n:=255) (k:=8) (t:=39062500000000000) (S:=11972621413014756705924586149611790497021399392059392)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 19) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact not_prime_fermat 9999999999999999989 2 (by decide) (by decide) (by decide +kernel) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_23 {q : ℕ} (hq : q.Prime) (hpq : 23 < q) : ¬ Window 23 q := by
  intro hw
  have lo : W 23 99999999999999999999981 < 10^(23*99999999999999999999981-1) :=
    lower_fixed (p:=23) (q:=99999999999999999999981) (d:=19) (n:=513) (k:=9) (t:=195312499999999999999) (S:=100433627766186892221372630771322662657637687111424552206336)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(23*99999999999999999999984) ≤ W 23 99999999999999999999984 :=
    upper_fixed (p:=23) (q:=99999999999999999999984) (d:=16) (n:=8191) (k:=13) (t:=12207031250000000000) (S:=100433627766186892221372630771322662657637687111424552206336)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 23) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=13) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_29 {q : ℕ} (hq : q.Prime) (hpq : 29 < q) : ¬ Window 29 q := by
  intro hw
  have lo : W 29 99999999999999999999999999970 < 10^(29*99999999999999999999999999970-1) :=
    lower_fixed (p:=29) (q:=99999999999999999999999999970) (d:=30) (n:=4097) (k:=12) (t:=24414062499999999999999999) (S:=13803492693581127574869511724554050904902217944340773110325048447598592)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(29*99999999999999999999999999973) ≤ W 29 99999999999999999999999999973 :=
    upper_fixed (p:=29) (q:=99999999999999999999999999973) (d:=27) (n:=1023) (k:=10) (t:=97656250000000000000000000) (S:=13803492693581127574869511724554050904902217944340773110325048447598592)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 29) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact not_prime_fermat 99999999999999999999999999971 2 (by decide) (by decide) (by decide +kernel) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_31 {q : ℕ} (hq : q.Prime) (hpq : 31 < q) : ¬ Window 31 q := by
  intro hw
  have lo : W 31 9999999999999999999999999999966 < 10^(31*9999999999999999999999999999966-1) :=
    lower_fixed (p:=31) (q:=9999999999999999999999999999966) (d:=34) (n:=16385) (k:=14) (t:=610351562499999999999999999) (S:=56539106072908298546665520023773392506479484700019806659891398441363832832)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(31*9999999999999999999999999999969) ≤ W 31 9999999999999999999999999999969 :=
    upper_fixed (p:=31) (q:=9999999999999999999999999999969) (d:=31) (n:=1023) (k:=10) (t:=9765625000000000000000000000) (S:=56539106072908298546665520023773392506479484700019806659891398441363832832)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 31) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=5531) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_37 {q : ℕ} (hq : q.Prime) (hpq : 37 < q) : ¬ Window 37 q := by
  intro hw
  have lo : W 37 9999999999999999999999999999999999952 < 10^(37*9999999999999999999999999999999999952-1) :=
    lower_fixed (p:=37) (q:=9999999999999999999999999999999999952) (d:=48) (n:=2049) (k:=11) (t:=4882812499999999999999999999999999) (S:=31082702275611665134711390509176302506278509424834232340028998555822468563283335970816)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(37*9999999999999999999999999999999999956) ≤ W 37 9999999999999999999999999999999999956 :=
    upper_fixed (p:=37) (q:=9999999999999999999999999999999999956) (d:=44) (n:=2047) (k:=11) (t:=4882812500000000000000000000000000) (S:=31082702275611665134711390509176302506278509424834232340028998555822468563283335970816)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 37) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=29) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=5) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_41 {q : ℕ} (hq : q.Prime) (hpq : 41 < q) : ¬ Window 41 q := by
  intro hw
  have lo : W 41 99999999999999999999999999999999999999943 < 10^(41*99999999999999999999999999999999999999943-1) :=
    lower_fixed (p:=41) (q:=99999999999999999999999999999999999999943) (d:=57) (n:=4097) (k:=12) (t:=24414062499999999999999999999999999999) (S:=4171849679533027504677776769862406473833407270227837441302815640277772901915313574263597826048)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(41*99999999999999999999999999999999999999946) ≤ W 41 99999999999999999999999999999999999999946 :=
    upper_fixed (p:=41) (q:=99999999999999999999999999999999999999946) (d:=54) (n:=16383) (k:=14) (t:=6103515625000000000000000000000000000) (S:=4171849679533027504677776769862406473833407270227837441302815640277772901915313574263597826048)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 41) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=3) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_43 {q : ℕ} (hq : q.Prime) (hpq : 43 < q) : ¬ Window 43 q := by
  intro hw
  have lo : W 43 9999999999999999999999999999999999999999938 < 10^(43*9999999999999999999999999999999999999999938-1) :=
    lower_fixed (p:=43) (q:=9999999999999999999999999999999999999999938) (d:=62) (n:=4097) (k:=12) (t:=2441406249999999999999999999999999999999) (S:=34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985216)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(43*9999999999999999999999999999999999999999942) ≤ W 43 9999999999999999999999999999999999999999942 :=
    upper_fixed (p:=43) (q:=9999999999999999999999999999999999999999942) (d:=58) (n:=2047) (k:=11) (t:=4882812500000000000000000000000000000000) (S:=34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985216)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 43) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=3) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=7) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_47 {q : ℕ} (hq : q.Prime) (hpq : 47 < q) : ¬ Window 47 q := by
  intro hw
  have lo : W 47 99999999999999999999999999999999999999999999928 < 10^(47*99999999999999999999999999999999999999999999928-1) :=
    lower_fixed (p:=47) (q:=99999999999999999999999999999999999999999999928) (d:=72) (n:=4097) (k:=12) (t:=24414062499999999999999999999999999999999999) (S:=9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(47*99999999999999999999999999999999999999999999932) ≤ W 47 99999999999999999999999999999999999999999999932 :=
    upper_fixed (p:=47) (q:=99999999999999999999999999999999999999999999932) (d:=68) (n:=4095) (k:=12) (t:=24414062500000000000000000000000000000000000) (S:=9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 47) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=19) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=13) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_53 {q : ℕ} (hq : q.Prime) (hpq : 53 < q) : ¬ Window 53 q := by
  intro hw
  have lo : W 53 99999999999999999999999999999999999999999999999999913 < 10^(53*99999999999999999999999999999999999999999999999999913-1) :=
    lower_fixed (p:=53) (q:=99999999999999999999999999999999999999999999999999913) (d:=87) (n:=16385) (k:=14) (t:=6103515624999999999999999999999999999999999999999) (S:=40347654345107946713373737062547060536401653012956617387979052445947619094013143666088208645002153616185987062074179584)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(53*99999999999999999999999999999999999999999999999999916) ≤ W 53 99999999999999999999999999999999999999999999999999916 :=
    upper_fixed (p:=53) (q:=99999999999999999999999999999999999999999999999999916) (d:=84) (n:=16383) (k:=14) (t:=6103515625000000000000000000000000000000000000000) (S:=40347654345107946713373737062547060536401653012956617387979052445947619094013143666088208645002153616185987062074179584)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 53) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=3) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_59 {q : ℕ} (hq : q.Prime) (hpq : 59 < q) : ¬ Window 59 q := by
  intro hw
  have lo : W 59 99999999999999999999999999999999999999999999999999999999897 < 10^(59*99999999999999999999999999999999999999999999999999999999897-1) :=
    lower_fixed (p:=59) (q:=99999999999999999999999999999999999999999999999999999999897) (d:=103) (n:=131073) (k:=17) (t:=762939453124999999999999999999999999999999999999999999) (S:=709803441694928604052074031140629428079727891296209043243642772637343054798240159498233447962659731992932150006119314388217384402944)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(59*99999999999999999999999999999999999999999999999999999999900) ≤ W 59 99999999999999999999999999999999999999999999999999999999900 :=
    upper_fixed (p:=59) (q:=99999999999999999999999999999999999999999999999999999999900) (d:=100) (n:=8191) (k:=13) (t:=12207031250000000000000000000000000000000000000000000000) (S:=709803441694928604052074031140629428079727891296209043243642772637343054798240159498233447962659731992932150006119314388217384402944)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 59) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=29) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_61 {q : ℕ} (hq : q.Prime) (hpq : 61 < q) : ¬ Window 61 q := by
  intro hw
  have lo : W 61 9999999999999999999999999999999999999999999999999999999999891 < 10^(61*9999999999999999999999999999999999999999999999999999999999891-1) :=
    lower_fixed (p:=61) (q:=9999999999999999999999999999999999999999999999999999999999891) (d:=109) (n:=16385) (k:=14) (t:=610351562499999999999999999999999999999999999999999999999) (S:=11629419588729710248789180926208072549658261770997088964503843186890228609814366773219056811420217048972200345700258846936553626057834496)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(61*9999999999999999999999999999999999999999999999999999999999894) ≤ W 61 9999999999999999999999999999999999999999999999999999999999894 :=
    upper_fixed (p:=61) (q:=9999999999999999999999999999999999999999999999999999999999894) (d:=106) (n:=32767) (k:=15) (t:=305175781250000000000000000000000000000000000000000000000) (S:=11629419588729710248789180926208072549658261770997088964503843186890228609814366773219056811420217048972200345700258846936553626057834496)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 61) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact not_prime_fermat 9999999999999999999999999999999999999999999999999999999999893 2 (by decide) (by decide) (by decide +kernel) hq


theorem excluded_67 {q : ℕ} (hq : q.Prime) (hpq : 67 < q) : ¬ Window 67 q := by
  intro hw
  have lo : W 67 9999999999999999999999999999999999999999999999999999999999999999874 < 10^(67*9999999999999999999999999999999999999999999999999999999999999999874-1) :=
    lower_fixed (p:=67) (q:=9999999999999999999999999999999999999999999999999999999999999999874) (d:=126) (n:=32769) (k:=15) (t:=305175781249999999999999999999999999999999999999999999999999999) (S:=409173825987017733751648712103449894027080255755383098685411421012016724550584319360408761540738019643860835515945008876152157068235674131666065948672)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(67*9999999999999999999999999999999999999999999999999999999999999999877) ≤ W 67 9999999999999999999999999999999999999999999999999999999999999999877 :=
    upper_fixed (p:=67) (q:=9999999999999999999999999999999999999999999999999999999999999999877) (d:=123) (n:=32767) (k:=15) (t:=305175781250000000000000000000000000000000000000000000000000000) (S:=409173825987017733751648712103449894027080255755383098685411421012016724550584319360408761540738019643860835515945008876152157068235674131666065948672)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 67) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=5) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_71 {q : ℕ} (hq : q.Prime) (hpq : 71 < q) : ¬ Window 71 q := by
  intro hw
  have lo : W 71 99999999999999999999999999999999999999999999999999999999999999999999862 < 10^(71*99999999999999999999999999999999999999999999999999999999999999999999862-1) :=
    lower_fixed (p:=71) (q:=99999999999999999999999999999999999999999999999999999999999999999999862) (d:=138) (n:=16385) (k:=14) (t:=6103515624999999999999999999999999999999999999999999999999999999999) (S:=439347050248359021758841651141209165905243859209171546201245661387874763737449987335843817002333091518546963929054774914375807231981865204004737810631363657728)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(71*99999999999999999999999999999999999999999999999999999999999999999999866) ≤ W 71 99999999999999999999999999999999999999999999999999999999999999999999866 :=
    upper_fixed (p:=71) (q:=99999999999999999999999999999999999999999999999999999999999999999999866) (d:=134) (n:=16383) (k:=14) (t:=6103515625000000000000000000000000000000000000000000000000000000000) (S:=439347050248359021758841651141209165905243859209171546201245661387874763737449987335843817002333091518546963929054774914375807231981865204004737810631363657728)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 71) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=37) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=5) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_73 {q : ℕ} (hq : q.Prime) (hpq : 73 < q) : ¬ Window 73 q := by
  intro hw
  have lo : W 73 9999999999999999999999999999999999999999999999999999999999999999999999856 < 10^(73*9999999999999999999999999999999999999999999999999999999999999999999999856-1) :=
    lower_fixed (p:=73) (q:=9999999999999999999999999999999999999999999999999999999999999999999999856) (d:=144) (n:=16385) (k:=14) (t:=610351562499999999999999999999999999999999999999999999999999999999999) (S:=14396524142538228424993723224595141948383030778566133225922417832357880258148761185020930195532450742879746914027266864394266451377581759004827248578768524336431104)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(73*9999999999999999999999999999999999999999999999999999999999999999999999860) ≤ W 73 9999999999999999999999999999999999999999999999999999999999999999999999860 :=
    upper_fixed (p:=73) (q:=9999999999999999999999999999999999999999999999999999999999999999999999860) (d:=140) (n:=16383) (k:=14) (t:=610351562500000000000000000000000000000000000000000000000000000000000) (S:=14396524142538228424993723224595141948383030778566133225922417832357880258148761185020930195532450742879746914027266864394266451377581759004827248578768524336431104)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 73) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=7) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=79) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_79 {q : ℕ} (hq : q.Prime) (hpq : 79 < q) : ¬ Window 79 q := by
  intro hw
  have lo : W 79 9999999999999999999999999999999999999999999999999999999999999999999999999999838 < 10^(79*9999999999999999999999999999999999999999999999999999999999999999999999999999838-1) :=
    lower_fixed (p:=79) (q:=9999999999999999999999999999999999999999999999999999999999999999999999999999838) (d:=162) (n:=32769) (k:=15) (t:=305175781249999999999999999999999999999999999999999999999999999999999999999) (S:=1013065324433836171511818326096474890383898005918563696288002277756507034036354527929615978746851512277392062160962106733983191180520452956027069051297354415786421338721071661056)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(79*9999999999999999999999999999999999999999999999999999999999999999999999999999842) ≤ W 79 9999999999999999999999999999999999999999999999999999999999999999999999999999842 :=
    upper_fixed (p:=79) (q:=9999999999999999999999999999999999999999999999999999999999999999999999999999842) (d:=158) (n:=16383) (k:=14) (t:=610351562500000000000000000000000000000000000000000000000000000000000000000) (S:=1013065324433836171511818326096474890383898005918563696288002277756507034036354527929615978746851512277392062160962106733983191180520452956027069051297354415786421338721071661056)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 79) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact not_prime_fermat 9999999999999999999999999999999999999999999999999999999999999999999999999999839 2 (by decide) (by decide) (by decide +kernel) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact not_prime_fermat 9999999999999999999999999999999999999999999999999999999999999999999999999999841 2 (by decide) (by decide) (by decide +kernel) hq


theorem excluded_83 {q : ℕ} (hq : q.Prime) (hpq : 83 < q) : ¬ Window 83 q := by
  intro hw
  have lo : W 83 99999999999999999999999999999999999999999999999999999999999999999999999999999999826 < 10^(83*99999999999999999999999999999999999999999999999999999999999999999999999999999999826-1) :=
    lower_fixed (p:=83) (q:=99999999999999999999999999999999999999999999999999999999999999999999999999999999826) (d:=174) (n:=32769) (k:=15) (t:=3051757812499999999999999999999999999999999999999999999999999999999999999999999) (S:=2175541218577478036232553294038911497542013410209922757424923190068852981190050786259609609278379154099770693575665668158859588967025488852621393833027941793561932885341770625153958412288)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(83*99999999999999999999999999999999999999999999999999999999999999999999999999999999829) ≤ W 83 99999999999999999999999999999999999999999999999999999999999999999999999999999999829 :=
    upper_fixed (p:=83) (q:=99999999999999999999999999999999999999999999999999999999999999999999999999999999829) (d:=171) (n:=65535) (k:=16) (t:=1525878906250000000000000000000000000000000000000000000000000000000000000000000) (S:=2175541218577478036232553294038911497542013410209922757424923190068852981190050786259609609278379154099770693575665668158859588967025488852621393833027941793561932885341770625153958412288)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 83) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=7) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_89 {q : ℕ} (hq : q.Prime) (hpq : 89 < q) : ¬ Window 89 q := by
  intro hw
  have lo : W 89 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999807 < 10^(89*99999999999999999999999999999999999999999999999999999999999999999999999999999999999999807-1) :=
    lower_fixed (p:=89) (q:=99999999999999999999999999999999999999999999999999999999999999999999999999999999999999807) (d:=193) (n:=32769) (k:=15) (t:=3051757812499999999999999999999999999999999999999999999999999999999999999999999999999) (S:=306180206916083902309240650087602475282639486413866622577088471913520022894784390350900738050555138105234536857820245071373614031482942161565170086143298589738273508330367307539078392896587187265470464)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(89*99999999999999999999999999999999999999999999999999999999999999999999999999999999999999810) ≤ W 89 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999810 :=
    upper_fixed (p:=89) (q:=99999999999999999999999999999999999999999999999999999999999999999999999999999999999999810) (d:=190) (n:=262143) (k:=18) (t:=381469726562500000000000000000000000000000000000000000000000000000000000000000000000) (S:=306180206916083902309240650087602475282639486413866622577088471913520022894784390350900738050555138105234536857820245071373614031482942161565170086143298589738273508330367307539078392896587187265470464)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 89) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=10009) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_97 {q : ℕ} (hq : q.Prime) (hpq : 97 < q) : ¬ Window 97 q := by
  intro hw
  have lo : W 97 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999781 < 10^(97*9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999781-1) :=
    lower_fixed (p:=97) (q:=9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999781) (d:=219) (n:=32769) (k:=15) (t:=305175781249999999999999999999999999999999999999999999999999999999999999999999999999999999999) (S:=5648027917416434993898217684409255726702707823703155049366803861725387660722396999811747841990459993941795730996567993156246593731756781895253106176973892212861592182965432241145264144985407055447514718957669060731469824)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hi : 10^(97*9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999785) ≤ W 97 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999785 :=
    upper_fixed (p:=97) (q:=9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999785) (d:=215) (n:=32767) (k:=15) (t:=305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000) (S:=5648027917416434993898217684409255726702707823703155049366803861725387660722396999811747841990459993941795730996567993156246593731756781895253106176973892212861592182965432241145264144985407055447514718957669060731469824)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨hl,hu⟩ := fit_interval (by decide : 13 ≤ 97) hpq (by decide) (by decide) lo hi hw
  interval_cases q
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=3) (by decide +kernel) (by decide) (by decide +kernel)) hq
  · exact (Nat.not_prime_of_dvd_of_lt (m:=2) (by decide +kernel) (by decide) (by decide +kernel)) hq


theorem excluded_13_to_100 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hl : 13 ≤ p) (hu : p ≤ 100) : ¬ Window p q := by
  have cover : ∀ j ∈ Finset.Icc 13 100, j.Prime → j ∈ ([13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) := by decide +kernel
  have h := cover p (Finset.mem_Icc.mpr ⟨hl,hu⟩) hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_13 hq hpq
  · exact excluded_17 hq hpq
  · exact excluded_19 hq hpq
  · exact excluded_23 hq hpq
  · exact excluded_29 hq hpq
  · exact excluded_31 hq hpq
  · exact excluded_37 hq hpq
  · exact excluded_41 hq hpq
  · exact excluded_43 hq hpq
  · exact excluded_47 hq hpq
  · exact excluded_53 hq hpq
  · exact excluded_59 hq hpq
  · exact excluded_61 hq hpq
  · exact excluded_67 hq hpq
  · exact excluded_71 hq hpq
  · exact excluded_73 hq hpq
  · exact excluded_79 hq hpq
  · exact excluded_83 hq hpq
  · exact excluded_89 hq hpq
  · exact excluded_97 hq hpq

#print axioms excluded_13_to_100

end SemiprimeBounds
