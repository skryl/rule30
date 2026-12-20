import Rule30.LampStopShuttleSwitchStep

/-!
One cursor comparison reverses every later cursor and the complete
alarm train. The detector is checked even while the intervention
propagates across the current packet.
-/
namespace Rule30.LampStop.Shuttle.Switch
open Packet TritLatch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2400000

def Inverts (u : Commands) := ∀ p,trit.execute (stateBit p) u=stateBit (!p)
def due (l : Nat) (u : Commands) := 3456*l+216*u.length+21

variable {x y : Row} {u : Commands} {p b c : Bool} {w a : Word}

theorem nextPin (h : Live x (stateBit p) (queue (a++b::w) u)) :
    run x (3456*a.length+218) (site w.length u)=visit p a := by
  rw [run_add]
  exact h.drop.cursor.2.2

theorem chain (h : Live x (stateBit p) (queue (b::(a++c::w)) u)) :
    let t := 3456+(3456*a.length+218)
    let j := site w.length u
    cut x (a++c::w).length u t j=(!run x t j) := by
  dsimp only
  rw [later,run_add x 3456,nextPin h.edited,nextPin h.normal,opposite]

theorem target (g : Inverts u) (p : Bool) (w : Word) :
    trit.execute (stateBit p) (queue w u)=stateBit (!visit p w) := by
  rw [queue,Machine.execute_append,action,g]

theorem report (h : Live x (stateBit p) (queue w u)) (g : Inverts u) (t : Nat) :
    pulse.fires (run x t) ↔ due w.length u≤t ∧ (t-due w.length u)%17=0 ∧ visit p w=false := by
  rw [h.alarm (target g p w),size,show 216*(16*w.length+u.length)+21=due w.length u by
    unfold due;omega,Bool.not_eq_true']

private theorem low (h : ∀i : Int,i≤1 → x i=y i) : pulse.fires x ↔ pulse.fires y := by
  have q (i : Fin pulse.pattern.length) :
      x ((-6:Int)+↑i.val)=y ((-6:Int)+↑i.val) := by
    apply h
    have a : i.val<8 := i.isLt
    change -6+↑i.val≤(1:Int)
    omega
  exact ⟨fun a i => (q i).symm.trans (a i),fun a i => (q i).trans (a i)⟩

theorem prior (x : Row) (l : Nat) (u : Commands) (t : Nat) (h : t<432) :
    pulse.fires (cut x l u t) ↔ pulse.fires (run x t) := by
  rw [cut]
  split
  · rfl
  rename_i e
  apply low
  intro i a
  rw [unchanged _ _ _ _ (by unfold site origin;omega),←run_add,Nat.add_sub_of_le (by omega)]

theorem releaseAt (x : Row) (b : Bool) (w : Word) (u : Commands) (t : Nat) (h : 432≤t) :
    cut x w.length u t=run (exitRow x (origin (rest b++queue w u).length)) (t-432) := by
  rw [cut,if_neg (by omega),exitRow,altered,←run_add,site,
      List.length_append,size,show (rest b).length=14 by rw [rest,List.length_append,Shuttle.size];rfl,
      show 214+(t-432)=t-218 by omega]

theorem changed (h : Live x (stateBit p) (queue (b::w) u)) (g : Inverts u) (t : Nat) :
    pulse.fires (cut x w.length u t) ↔ due (w.length+1) u≤t ∧
      (t-due (w.length+1) u)%17=0 ∧ visit p (b::w)=true := by
  by_cases q : t<432
  · rw [prior _ _ _ _ q,report h g,List.length_cons]
    simp [show ¬due (w.length+1) u≤t by unfold due;omega]
  rw [split] at h
  have e : (rest b++queue w u).length=14+(16*w.length+u.length) := by
    rw [List.length_append,size,rest,List.length_append,Shuttle.size];rfl
  have j := h.cross (by rw [e];omega)
  have v : trit.execute (stateBit (!p)) (rest b++queue w u)=stateBit (visit p (b::w)) := by
    rw [Machine.execute_append,act,change,target g,opposite,Bool.not_not,visit]
  rw [releaseAt x b _ _ t (by omega),j.alarm v,e,Nat.sub_sub,
    show 432+(216*(14+(16*w.length+u.length))+21)=due (w.length+1) u by unfold due;omega,
    show 216*(14+(16*w.length+u.length))+21≤t-432 ↔ due (w.length+1) u≤t by unfold due;omega]

end Rule30.LampStop.Shuttle.Switch
