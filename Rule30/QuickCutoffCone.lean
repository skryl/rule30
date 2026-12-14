import Rule30.QuickCutoffEdit

/-!
The clock differs only to the left of site −6 at the cutoff.
Physical copies can be read several ticks later, on both ordinary
and edited runs.
-/
namespace Rule30.Quick.Return.Cutoff

variable {x n limit : Nat}

theorem keep_cone (h : Safe x) (limit t : Nat) (i : Int) (hi : -6≤i)
    (a : (t:Int)≤↑limit+i+6) :
    run (capped limit x) t i=run (start x) t i := by
  induction t generalizing i with
  | zero => exact keep h _ _ (by omega) _ hi
  | succ t ih =>
    by_cases e : t+1≤limit
    · exact keep h _ _ e _ hi
    rw [run,run,step,step,ih _ (by omega) (by omega),ih _ hi (by omega),
      ih _ (by omega) (by omega)]

theorem keep_four (h : Safe x) (limit t : Nat) (a : t≤limit+4) (i : Int) (hi : 1≤i) :
    run (capped limit x) t i=run (start x) t i :=
  keep_cone h _ _ _ (by omega) (by omega)

theorem edit_cone (h : Safe x) (p : transfer (word (resume x) n)=true) (v : Bool)
    (t : Nat) (i : Int) (hi : -6≤i) (a : (time n:Int)+↑t≤↑limit+i+6) :
    run (edit (capped limit x) n v) t i=run (edit (start x) n v) t i := by
  induction t generalizing i with
  | zero =>
    rw [run,run,edit,edit,put,put,keep_cone h _ _ i hi (by omega)]
  | succ t ih =>
    by_cases e : time n+(t+1)≤limit
    · exact edit_before h p v _ e _ hi
    rw [run,run,step,step,ih _ (by omega) (by omega),ih _ hi (by omega),
      ih _ (by omega) (by omega)]

theorem edit_four (h : Safe x) (p : transfer (word (resume x) n)=true) (v : Bool)
    (t : Nat) (a : time n+t≤limit+4) (i : Int) (hi : 1≤i) :
    run (edit (capped limit x) n v) t i=run (edit (start x) n v) t i :=
  edit_cone h p v _ _ (by omega) (by omega)

end Rule30.Quick.Return.Cutoff
