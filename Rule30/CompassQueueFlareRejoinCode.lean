import Rule30.CompassQueueFlareRejoinMove

/-! Fixed periodic exteriors and fixed raw observer shape.
The scheduled command is read on every input. For words of
length at most three it is also the only possible mark. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
open Pulse (Word)
open CTS (initial next halted)
open Prefix (alarm)
open Focus.Path (state)

def width (w : Word) (m : Nat) := (pos w m+25-start w m).toNat
def code (m : Nat) : Encoding where
  left := ⟨List.ofFn (fun i : Fin 143 => bit (46-↑i.val)),by rw [List.length_ofFn];decide⟩
  right := Watched.code.right
  start w := start w m
  data w := List.ofFn fun i : Fin (width w m) => board w m (start w m+↑i.val)

variable (w : Word) (m : Nat)

theorem fromWord : (code m).row w=board w m := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    rw [wall _ _ _ h]
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    apply same
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show start w m+↑(i-start w m).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blank _ _ _ (by unfold width at h;omega)]
  have z (j : Nat) : Watched.code.right.read j=false := by simp [Watched.code,Period.read]
  exact z _

theorem placed : (clock w m).x=(code m).row w := (fromWord ..).symm

theorem rawObserver :
    Halts next target.marked (initial program w) ↔
      ∃ i,(clock w m).RawReport [1,1,1,0] 3 i 0 :=
  (clock w m).rawObserver (p:=target) (loaded ..) rfl

theorem response :
    alarm.eventually ((code m).row w) ↔ target.marked (state program w 3) := by
  rw [fromWord,verdict]

theorem silent (e : ¬Halts next target.marked (initial program w)) :
    ∀ t,¬alarm.fires (run ((code m).row w) t) := by
  rw [fromWord]
  exact quiet w m e

private theorem short (l : w.length≤3) :
    halted (state program w 6) ∧ ∀ i : Fin 6,i.val≠3 → ¬target.marked (state program w i) := by
  unfold halted Plan.Target.marked
  match w with
  | [] => decide
  | [a] => cases a <;> decide
  | [a,b] => cases a <;> cases b <;> decide
  | [a,b,c] => cases a <;> cases b <;> cases c <;> decide
  | _::_::_::_::_ => simp only [List.length_cons] at l;omega

theorem correct (l : w.length≤3) :
    Halts next target.marked (initial program w) ↔ alarm.eventually ((code m).row w) := by
  rw [response]
  obtain ⟨h,g⟩ := short w l
  refine ⟨?_,fun z => ⟨3,z⟩⟩
  rintro ⟨i,p⟩
  by_cases a : i<6
  · by_cases e : i=3
    · rw [e] at p
      exact p
    exact False.elim (g ⟨i,a⟩ e p)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 6≤i by omega)
  rw [Focus.Path.plus] at p
  exact False.elim (Queue.silent (p:=target) h j p)

theorem empty : ∀ t,¬alarm.fires (run ((code m).row []) t) :=
  fun t h => (by unfold Plan.Target.marked;decide : ¬target.marked (state program [] 3)) ((response [] m).mp ⟨t,h⟩)

theorem planned {u : Word} (h : u.length=3) :
    ticks (u++w)=2*Focus.duration program u w.length := by
  rw [ticks,count,List.length_append,List.take_left' h,h,if_neg (by omega),
    show 3+w.length-3=w.length by omega]

theorem location {u v : Word} (h : u.length=3) (l : w.length=v.length) :
    ticks (u++w)=ticks (u++v) ∧ station (u++w) m=station (u++v) m := by
  rw [station,station,planned _ h,planned _ h,l]
  exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
