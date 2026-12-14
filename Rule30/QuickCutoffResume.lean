import Rule30.QuickCutoffLabel

/-!
At an aligned time the entire row carries the shorter remaining
clock. In particular, replacing one captured bit in a diagnostic
copy requires no reset of the clock or of the untouched cells.
-/
namespace Rule30.Quick.Return.Cutoff

variable {x y limit k : Nat}

private theorem next_cell (h : Safe x) (t : Nat) (ht : t≤limit+1) :
    run (capped limit x) t (-4)=wall (4+t) 4 := by
  have eq : run (capped limit x) t (-4)=run (start x) t (-4) := by
    cases t with
    | zero => exact keep h _ _ (by omega) _ (by decide)
    | succ t =>
      rw [run,run,step,step,keep h _ _ (by omega) _ (by decide),
        keep h _ _ (by omega) _ (by decide),keep h _ _ (by omega) _ (by decide)]
  rw [eq,stock h _ _ (by decide)]
  rfl

theorem suffix (h : Safe x) (r : Safe y) (a : k≤limit) (align : k%8=0) (t : Nat)
    (i : Int) (hi : i≤ -5) :
    run (capped limit x) (k+t) i=run (capped (limit-k) y) t i := by
  have e (s : Nat) : run (capped limit x) (k+s) (-5)=run (capped (limit-k) y) s (-5) := by
    simp only [site h,site r,show (k+s≤limit+1)↔(s≤limit-k+1) by omega,
      wall,wall,show (4+(k+s))%8=(4+s)%8 by omega]
  have u (s : Nat) :
      (run (capped limit x) (k+s) (-5) || run (capped limit x) (k+s) (-4))=
      (run (capped (limit-k) y) s (-5) || run (capped (limit-k) y) s (-4)) := by
    rw [e]
    by_cases b : s≤limit-k+1
    · rw [next_cell h _ (by omega),next_cell r _ b,
        wall,wall,show (4+(k+s))%8=(4+s)%8 by omega]
    rw [site r,if_neg b]
    rfl
  suffices ∀ d : Nat, ∀ s : Nat, ∀ j : Int, -5-↑d≤j → j≤ -5 →
      run (capped limit x) (k+s) j=run (capped (limit-k) y) s j from
    this (-5-i).toNat t i (by omega) hi
  intro d
  induction d with
  | zero =>
    intro s j lo hi
    rw [show j= -5 by omega,e]
  | succ d ih =>
    intro s j lo hi
    by_cases low : j= -5
    · rw [low,e]
    have v := ih (s+1) (j+1) (by omega) (by omega)
    rw [←Nat.add_assoc,run,run,step,step,Int.add_sub_cancel,localRule,localRule] at v
    by_cases m : j= -6
    · rw [show j+1= -5 by omega,show (-5:Int)+1= -4 by decide,u s,Bool.xor_left_inj] at v
      exact v
    rw [ih s (j+1) (by omega) (by omega),ih s (j+1+1) (by omega) (by omega),
      Bool.xor_left_inj] at v
    exact v

theorem restart (h : Safe x) (r : Safe y) (a : k≤limit) (align : k%8=0)
    (e : run (start x) k=start y) : run (capped limit x) k=capped (limit-k) y := by
  funext i
  by_cases lo : i≤ -5
  · exact suffix h r a align 0 i lo
  rw [keep h _ _ a _ (by omega),data _ _ _ (by omega),e]

theorem restart_edit (h : Safe x) (r : Safe y) (a : k≤limit) (align : k%8=0)
    {v : Bool} (e : put (run (start x) k) v=start y) :
    put (run (capped limit x) k) v=capped (limit-k) y := by
  funext i
  by_cases lo : i≤ -5
  · rw [put,if_neg (by omega)]
    exact suffix h r a align 0 i lo
  rw [data _ _ _ (by omega),←e,put,put,keep h _ _ a _ (by omega)]

end Rule30.Quick.Return.Cutoff
