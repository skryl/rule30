import Rule30.DoubleRelayWatchColumnBoard

/-!
The same fixed key handles every countdown within the capacity.
The zero-contact actuation and the passing of the binary borrow
are measured on the actual row that drives the site-two detector.
-/
namespace Rule30.Two.Feedback.Five.Watch.Window.Rig
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Recurrent

def time (c : Rig) (n : Nat) := n+13*c.w
def date (c : Rig) (n : Nat) := c.time n+lag c.age

variable (c : Rig) (a n : Nat) (q : Bool)

theorem amount (fit : a<2^c.w) :
    OutPort.opening (c.packet a q) c.w=a ∧
      OutPort.closing (c.packet a q) c.w+q.toNat=
        a+2^c.w*(q && decide (a=0)).toNat := by
  obtain ⟨e,f,w⟩ := OutPort.subtract (c.armed a q) fit
  rw [f,gate] at w
  exact ⟨e,w⟩

theorem release (fit : a<2^c.w) :
    Key.Open (run (c.board a q n) (c.time n)) (index c.age) true ∧
      run (c.board a q n) (c.time n) (pin c.age)=(q && decide (a=0)) := by
  rw [time,run_add,c.reach,c.base]
  exact openBank (c.armed a q) fit

theorem response (fit : a<2^c.w) (ok : n≤c.capacity) :
    Report (c.board a q n) (q && decide (a=0)) (c.date n) := by
  obtain ⟨h,e⟩ := c.release a n q fit
  rw [←e]
  exact late (c.boardBlank a q n) (by unfold time age;omega) h

theorem approach (i : Nat) (h : i≤n) :
    run (c.input a n q) i=c.input a (n-i) (Layout.flip q i) := by
  induction i generalizing q n with
  | zero => rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.add_comm i,run_add,stepInput,ih _ _ (by omega),
        Nat.add_comm 1,Nat.succ_sub_succ_eq_sub,Clock.alternate]

theorem contact (i : Nat) (h : i≤n) :
    run (c.input a n q) i (c.site-↑(n-i)-1)=Layout.flip q i ∧
      (run (c.input a n q) i c.site=true ↔ i=n) := by
  rw [approach _ _ _ _ i h]
  have v := c.fields a (Layout.flip q i) (n-i)
  rw [v.1,v.2.2.2]
  exact ⟨rfl,by omega⟩

theorem terminal (fit : a<2^c.w) :
    let x := c.input a n q
    let e := !run x n (c.site-1)
    run x (n+1) c.site=e ∧
    run x (c.time (n+1)) (pin c.age)=(e && decide (a=0)) := by
  have m := (c.contact a n q n (Nat.le_refl _)).1
  rw [Nat.sub_self,Int.natCast_zero,Int.sub_zero] at m
  have e : run (c.input a n q) (n+1)=c.board a (!Layout.flip q n) 0 := by
    rw [run_add,c.approach _ _ _ _ (Nat.le_refl _),Nat.sub_self,c.arrival]
  have k : Layout.flip q (n+1)=(!Layout.flip q n) := by
    rw [Clock.alternate]
    unfold Layout.flip
    split <;> simp
  have b := c.bit a (!Layout.flip q n) 0
  rw [edge,Int.natCast_zero,Int.sub_zero] at b
  simp only [m,e,b]
  exact ⟨rfl,by rw [form,(c.release a (n+1) _ fit).2,k]⟩

theorem feedback (fit : a<2^c.w) (ok : n+1≤c.capacity) :
    let x := c.input a n q
    Report x (run x (c.time (n+1)) (pin c.age)) (c.date (n+1)) := by
  simp only [form]
  exact late (c.boardBlank a _ _) (by unfold time age;omega) (c.release a _ _ fit).1

theorem clock (fit : a<2^c.w) (ok : n+1≤c.capacity) :
    Report (c.input a n false) (decide (n%2=0) && decide (a=0)) (c.date (n+1)) := by
  have e : Layout.flip false (n+1)=decide (n%2=0) := by
    rw [Clock.alternate];by_cases p : n%2=0 <;> simp [Layout.flip,p]
  rw [form,e]
  exact c.response _ _ _ fit ok

theorem prepared (fit : a<2^c.w) (eq : c.capacity=n+1) :
    Armed (c.input a n q) (Rule30.Rotor.Front.Pair.Compass.Queue.Flare.site 0) := by
  rw [form]
  have z := (c.release a (n+1) (Layout.flip q (n+1)) fit).1
  rw [show c.time (n+1)=c.age by unfold time age;omega] at z
  exact Window.armed z

end Rule30.Two.Feedback.Five.Watch.Window.Rig
