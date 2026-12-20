import Rule30.BobbinRelayRailProfileExterior

/-!
An arbitrary finite number of visible controller updates between the
first physical write and a programmed release. The recovered bit then
selects one of two states in a fresh, arbitrary instruction stream.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Seed
open RingScan Shadow.Control
set_option Elab.async false

theorem ordinaryUpdates (y v : Bool) (k : Nat) (s : Tape) :
    Contact.Ready (passes (change y v (blank k s)) (3*k))
      (21+36*k) (apparent k) s := by
  induction k generalizing s with
  | zero => exact (initial y v s).active (heads y v).1
  | succ k ih =>
    rw [blankAdd,show 3*(k+1)=3*k+3 by omega,passes_add,
      show 21+36*(k+1)=21+36*k+36 by omega]
    exact (visibleStep (ih (packed false s))).2

def display (k : Nat) := date (21+36*(k+1)) (3*(k+1))
def displaySite (k i : Nat) : Int := ↑(1+display k : Nat)-↑(21+36*k+i : Nat)

theorem visible (y v : Bool) (k : Nat) (s : Tape) (i : Nat) (hi : i<36) :
    run (diagnostic y v (blank (k+1) s)) (display k) (displaySite k i)=
      register false (apparent (k+1)) i := by
  rw [displaySite,display,inspect _ _ _ _ _ _ (by omega) (by omega),
    blankAdd,show 3*(k+1)=3*k+3 by omega,passes_add]
  exact (visibleStep (ordinaryUpdates y v k (packed false s))).1 i hi

theorem hiddenWhileRunning (y v : Bool) (k i : Nat) (hi : i<36) :
    run (diagnostic y v constant) (display k) (displaySite k i)=
      register false (apparent (k+1)) i := by
  rw [extend (k+1)]
  exact visible _ _ _ _ _ hi

def released (y v : Bool) (n : Nat) (f : Program) :=
  passes (runUp y v n (supply f)) 12

theorem ready (y v : Bool) (n : Nat) (f : Program) :
    Contact.Ready (released y v n f) (stopAt n) (hidden v) (stock f 0) := by
  obtain ⟨h,e⟩ := stored y v n (supply f)
  rw [show 16=12+4 by decide,join,latent] at h
  obtain ⟨a,b⟩ := List.append_inj h (size _ _ 12)
  exact ⟨(front (k:=1) b).1,restore waiting a e⟩

theorem next (y v : Bool) (n : Nat) (f : Program) (k : Nat) :
    Contact.Ready (passes (released y v n f) (3*k))
      (stopAt n+36*k) (value (hidden v) f k) (stock f k) := by
  induction k with
  | zero => exact ready _ _ _ _
  | succ k ih =>
    obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le (show 36≤stopAt n+36*k by unfold stopAt count;omega)
    rw [Nat.add_comm 36 r] at h
    rw [h] at ih
    rw [value,update,Nat.zero_add,show 3*(k+1)=3*k+3 by omega,passes_add,
      show stopAt n+36*(k+1)=r+36+36 by omega]
    exact (Contact.advance ih).2

theorem data (y v : Bool) (n : Nat) (f : Program) (k i : Nat) (hi : i<36) :
    passes (released y v n f) (3*(k+1)) (stopAt n+36*k+i)=
      register (f k) (value (hidden v) f (k+1)) i := by
  have h := next y v n f k
  rw [Rail.expose f k] at h
  let x := passes (released y v n f) (3*k)
  have e (r : Nat) (hr : r<36) : drop x (stopAt n+36*k) r=mask (f k) r :=
    (congrFun h.tail r).trans (if_pos hr)
  have a := congrFun (read x (stopAt n+36*k)) i
  rw [h.active,compare e _ hi,output _ _ _ hi] at a
  rw [show 3*(k+1)=3*k+3 by omega,passes_add,value,update,Nat.zero_add]
  exact a

def waitTo (n k : Nat) := date (stopAt n+36*(k+1)) (depth n+12+3*(k+1))
def outlet (n k i : Nat) : Int := ↑(1+waitTo n k : Nat)-↑(stopAt n+36*k+i : Nat)

theorem dispatch (y v : Bool) (n : Nat) (f : Program) (k i : Nat) (hi : i<36) :
    run (diagnostic y v (prepare n f)) (waitTo n k) (outlet n k i)=
      register (f k) (value (hidden v) f (k+1)) i := by
  rw [outlet,waitTo,inspect _ _ _ _ _ _ (by unfold depth stopAt;omega)
    (by omega),passes_add,passes_add]
  exact data _ _ _ _ _ _ hi

theorem xor (y v : Bool) (n : Nat) (f : Program) :
    run (diagnostic y v (prepare n f)) (waitTo n 0) (outlet n 0 3)=(v ^^ f 0) := by
  have h (v z : Bool) : register z (act z (hidden v)) 3=(v ^^ z) := by
    decide +revert +kernel
  rw [dispatch _ _ _ _ _ _ (by decide)];exact h v (f 0)

theorem response (y : Bool) (n : Nat) (f : Program) :
    run (source y (prepare n f)) (1+waitTo n 0) (outlet n 0 3)=(y ^^ f 0) := by
  rw [run_add,←ordinary,xor]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Seed
