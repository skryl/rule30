import Rule30.HiddenTileDrumListen

/-! Each seed changes at most one site of a fixed periodic field.
The test on 11001 checks every tick. -/
namespace Rule30.HiddenTile.Drum

def code : Encoding where
  left := ⟨List.ofFn (fun i : Fin 13 => field 0 (-1-↑i.val)),by simp⟩
  right := ⟨List.ofFn (fun i : Fin 13 => field 0 (1+↑i.val)),by simp⟩
  start w := Drum.start w.tail.length
  data w := [w.head?.getD false]

def seed (b : Bool) (m : Nat) := code.row (b::List.replicate m false)

theorem material (b : Bool) (m : Nat) (i : Int) :
    seed b m i=if i=start m then b else field 0 i := by
  rw [seed,Encoding.row]
  simp only [code,List.tail_cons,List.length_replicate,List.head?_cons,Option.getD_some,
    List.length_singleton]
  split
  · rename_i l
    rw [if_neg (by omega)]
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn,field]
    apply repeatLane
    unfold start at *
    omega
  rename_i l
  split
  · rename_i g
    rw [if_pos (by omega)]
    simp
  rename_i g
  rw [if_neg (by omega)]
  simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn,field]
  apply repeatLane
  unfold start at *
  omega

theorem sole (m : Nat) (i : Int) :
    seed false m i≠seed true m i ↔ i=start m := by
  rw [material,material]
  split <;> simp_all

theorem high (m : Nat) : State (seed true m) (start m) 0 := by
  apply arm (n:=0)
  · intro i hi
    rw [material,if_neg (by omega)]
  · unfold start;omega
  rw [material,if_pos rfl]

theorem low (m t : Nat) : run (seed false m) t=field t := by
  induction t with
  | zero =>
    funext i
    rw [run,material]
    split
    · rename_i h
      rw [h,field,repeatLane _ (j:=0) (by unfold start;omega)]
      decide
    rfl
  | succ t ih => rw [run,ih,advance]

theorem answer (b : Bool) (m : Nat) :
    alarm.eventually (seed b m) ↔ b=true := by
  cases b with
  | false =>
    constructor
    · rintro ⟨t,p⟩
      rw [low,firing] at p
      exact False.elim (quiet t p)
    simp
  | true => exact ⟨fun _ => rfl,fun _ => ⟨_,(high m).first.1⟩⟩

theorem first (m : Nat) : First (seed true m) (91*m+182) := by
  rw [show 91*m+182=date m+7*13+4 by unfold date;omega]
  have q := positive (waiting (high m)) (fun _ _ => by unfold fixed;omega)
    (by unfold date;omega) (by unfold date fixed;omega) (received (high m))
  unfold fixed at q
  exact q

theorem tests (b : Bool) (m k : Nat) (l : k≤m) :
    run (seed b m) (date k) 13=(b && decide (k=m)) := by
  cases b with
  | false => rw [low,(phase k).2];rfl
  | true =>
    by_cases e : k=m
    · rw [e,received (high m)];simp
    obtain ⟨a,p⟩ := (high m).seen (date k)
    rw [p _ (by unfold date start;omega),
      front,if_pos (by unfold date start;omega),show date k%7=3 by unfold date;omega,
      repeatLane 3 (j:= -1) (by unfold start date;omega),decide_eq_false e]
    decide

def edit (x : Row) (v : Bool) : Row := fun i => if i=13 then v else x i

theorem change (m : Nat) (v : Bool) :
    let x := seed true m
    step (edit (run x (date m-2)) v) 12=step (run x (date m-2)) 12 ∧
    step (edit (run x (date m)) v) 12=(!v) := by
  dsimp only
  have q := masked (high m)
  constructor
  · rw [step,step,edit,if_neg (by decide),edit,if_neg (by decide),edit,if_pos (by decide),
      q.1,localRule,localRule]
    simp
  rw [step,edit,if_neg (by decide),edit,if_neg (by decide),edit,if_pos (by decide),
    q.2.2.2,covered (high m) (Nat.le_refl _) _ (by decide),field,
    show date m%7=3 by unfold date;omega,
    repeatLane 3 (j:= -3) (by unfold date;omega)]
  cases v <;> decide

theorem injection (m k : Nat) :
    First (edit (run (seed false m) (date k)) true) 95 := by
  let t := date k
  let y := edit (run (seed false m) t) true
  have g : Before y (field (7*(t/7)+3)) 13 := by
    intro i hi
    rw [show 7*(t/7)+3=t by unfold t date;omega]
    unfold y
    rw [edit,if_neg (by omega),low]
  have s := highThree (j:=13) g (by unfold t date;omega) (by unfold y;rw [edit,if_pos (by decide)])
  exact s.delayed (by decide) (by decide)

end Rule30.HiddenTile.Drum
