import Rule30.LampStopBorrowToggle
import Rule30.HiddenTileBirchFeed
import Rule30.LampStopBorrowPeriodicClock

/-!
One initial row supplies a potentially infinite list of 24-tick records.
Each cell needs only a finite prefix of the list. The proof below allows
an arbitrary eastern continuation at every record boundary.
-/
namespace Rule30.LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 1600000

abbrev Source := Nat → Word
def Legal (f : Source) := ∀n,(f n).Valid
def build (f : Source) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => plant (f n) (build f (n+1) k)
def stream (f : Source) (n : Nat) : Row :=
  fun i => if i≤0 then build f n ((-i).toNat/24+1) i else false

variable {f g : Source} {x y : Row} {m n p : Nat}

theorem localize (w : Word) (i : Int) (h : ∀k,i+24≤k → k≤0 → x k=y k) :
    plant w x i=plant w y i := by
  rw [plant,plant]
  split
  · exact HiddenTile.Birch.sameUnder _ _ _ _ (by omega) (fun k l u => h k (by omega) (by omega))
  rfl

theorem agree (f : Source) (n r s : Nat) (i : Int)
    (l : i≤0) (a : 0<i+24*↑r) (b : 0<i+24*↑s) :
    build f n r i=build f n s i := by
  induction r generalizing s n i with
  | zero => omega
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [build,build]
      exact localize (f n) _ (fun k h e => ih _ _ _ e (by omega) (by omega))

theorem layer (h : Fits x (stream f n)) :
    Fits x (plant (f n) (stream f (n+1))) := by
  intro i l
  rw [h i l,stream,if_pos l,build]
  apply localize
  intro k b u
  rw [stream,if_pos u]
  exact agree _ _ _ _ _ u (by omega) (by omega)

theorem at_record (a : Legal f) (h : Fits x (stream f n)) (k : Nat) :
    Fits (run x (24*k)) (stream f (n+k)) := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact step (layer ih) (a _)

theorem seen (a : Legal f) (h : Fits x (stream f n)) (k : Nat) :
    HiddenTile.Strip (run x (24*k)) (-23) 24 (f (n+k)).bits := sites (layer (at_record a h k))

theorem same (h : ∀k,f (n+k)=g (m+k)) : stream f n=stream g m := by
  have d (r : Nat) : build f n r=build g m r := by
    induction r generalizing n m with
    | zero => rfl
    | succ r ih =>
      rw [build,build,show f n=g m from h 0,ih (n:=n+1) (m:=m+1)]
      exact fun k => by simpa [Nat.add_assoc,Nat.add_comm 1] using h (k+1)
  funext i
  rw [stream,stream,d]

theorem fixed (a : Legal f) (l : 0<p) (h : ∀k,n≤k → f (k+p)=f k) :
    ∃b q : Nat,0<q ∧ b+q≤3^(24*(n+p)) ∧
      ∀i : Int,i≤ -24-↑b → stream f 0 (i-↑q)=stream f 0 i := by
  have e (k : Nat) := at_record a (x:=stream f 0) (n:=0) (fun _ _ => rfl) k
  have d : ∀k,n≤k → ∀i : Int,i≤0 →
      run (stream f 0) (24*(k+p)) i=run (stream f 0) (24*k) i := by
    intro k r i u
    have z : stream f (k+p)=stream f k := same (fun v => by
      rw [show k+p+v=k+v+p by omega,h _ (by omega)])
    rw [e (k+p) i u,e k i u,Nat.zero_add,Nat.zero_add,z]
  simpa using Periodic.clocks (by decide : 0<24) l d

theorem east (f : Source) (n : Nat) (i : Int) (l : 0<i) : stream f n i=false :=
  if_neg (by omega)

end Rule30.LampStop.Borrow.Toggle
