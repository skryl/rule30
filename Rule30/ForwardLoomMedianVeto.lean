import Rule30.ForwardLoomMedianLast

/-! Both full candidate words parse on every tape. One of
them is the genuine command. The other cannot be any command
of the traversal. -/
namespace Rule30.ForwardLoom.Median
open HiddenTile
open Sieve (Bits)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)

def editedView (d : Nat) (u v : Bits) : Row :=
  fun i => edit d u v (time d u v true) (i+↑(time d u v true))

private theorem effect (q : Clock) (j t a : Nat) (l : t=q.P*a) :
    Rightmost (fun i => Alder.change q.x t (q.tap j+↑t) t (i+↑t))
      (q.row a) (q.tap j) := by
  rw [Clock.row,←l,Alder.change,if_neg (by omega),Nat.sub_self,run]
  constructor
  · dsimp only
    rw [Ruler.frame,Mast.flip,if_pos rfl]
    simp
  intro i hi
  dsimp only
  rw [Ruler.frame,Mast.flip,if_neg (by omega)]

variable {d : Nat} {u v : Bits} (h : Fits d u v)

theorem noMark : ¬(reader h).Mark program.size 22 (editedView d u v) := by
  have a := effect (reader h) (address d+1) (time d u v true) (age d u v true)
    (by rw [frequency];rfl)
  rw [location,←actual] at a
  have l : (reader h).E+age d u v true=
      Rotor.Front.Pair.Compass.Queue.launch (address d) (payload true) := arrival h true
  exact Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork.noMark
    (v:=false::suffix) l (by rw [location h];exact a) _ _

theorem phaseSlot (d : Nat) : address d/3%24=22 := by
  have e (m : Nat) : work m%24=0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [work,cost,Nat.pow_succ,Nat.pow_succ 2];omega
  have f := e d
  unfold address index size
  omega

theorem high : (reader h).Mark program.size 22 ((reader h).row (age d u v true)) :=
  ⟨address d,_,phaseSlot d,(parsed h true _ _).mpr ⟨rfl,rfl⟩⟩

theorem low : ¬(reader h).Mark program.size 22 ((reader h).row (age d u v false)) := by
  rintro ⟨j,w,_,g⟩
  have z := ((parsed h false _ _).mp g).2
  exact Bool.false_ne_true (List.cons.inj z).1.symm

include h in
theorem invalid (b : Bool) (l : b≠choice u v) (j : Nat)
    (a : Focus.Path.live program (raw d u v) (j+1)) :
    elapsed program (raw d u v) j≠age d u v b := by
  intro e
  have z := (moving h a).2.1
  rw [e] at z
  obtain ⟨r,g⟩ := (parsed h b _ _).mp z
  rw [show j=index d by unfold address at r;omega,(real h).1] at g
  have f : payload (choice u v)=payload b := g
  exact l (List.cons.inj f.symm).1

include h in
theorem spurious (l : u.count true≠v.count true) (j : Nat) :
    elapsed program (raw d u v) j≠age d u v true :=
  invalid h true (by rw [choice,decide_eq_false l];decide) j
    (fun i _ => (denied h l i).2)

end Rule30.ForwardLoom.Median
