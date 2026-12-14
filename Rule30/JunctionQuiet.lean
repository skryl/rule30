import Rule30.JunctionStrip

/-!
Every earlier observation is either a nine-cell slice of the stock
or a part of the final approach. Neither can contain any report.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Junction
open Ruler

/-- The three reports, with the site at −1 as the least significant bit. -/
def code (a : Fin 3) : Nat := if a=0 then 426 else if a=1 then 122 else 123

def sees (f : Fin 9 → Bool) (a : Fin 3) : Prop :=
  ∀ i : Fin 9, f i=(code a).testBit i.val

def quiet (f : Fin 9 → Bool) : Prop := ∀ a : Fin 3, ¬sees f a

def watch (y : Row) : Fin 9 → Bool := fun i => y (-1+i.val)

def report (y : Row) (a : Fin 3) : Prop := sees (watch y) a

def stop (y : Row) := ∃ a : Fin 3, report y a

theorem watch_at (x : Row) (t : Nat) (i : Fin 9) :
    watch (run x t) i=frame x t (-1+i.val-t) := by
  rw [watch,frame,Int.sub_add_cancel]

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

theorem stockQuiet (p : Int) : quiet (fun i => bit (p+i.val)) := by
  have check (k : Fin 101) : quiet (fun i => bit (k.val+i.val)) := by
    unfold quiet sees
    decide +revert +kernel
  let k : Fin 101 := ⟨(p%101).toNat,by omega⟩
  have same : (fun i : Fin 9 => bit (p+i.val))=(fun i : Fin 9 => bit (k.val+i.val)) := by
    funext i
    apply bit.same
    dsimp [k]
    omega
  rw [same]
  exact check k

theorem approachQuiet (r : Nat) (lt : r<41) :
    quiet (fun i => (strip r).testBit (40-r+i.val)) := by
  have check (k : Fin 41) : quiet (fun i => (strip k.val).testBit (40-k.val+i.val)) := by
    unfold quiet sees
    decide +revert +kernel
  exact check ⟨r,lt⟩

variable {x : Row} {n p r t : Nat}

theorem before (h : Lane .left x 0 (606*n)) (bound : p<101*n) (lt : r<41) :
    quiet (watch (run x (41*p+r))) := by
  let b : Int := 606*n-47*p
  have lane : Lane .left (frame x (41*p)) (41*p) b := by
    simpa [b] using (h.left p).1
  have a := sectionFits lane r lt
  by_cases last : p+1=101*n
  · have e : watch (run x (41*p+r))=(fun i : Fin 9 => (strip r).testBit (40-r+i.val)) := by
      funext i
      rw [watch_at,add,show -1+(i.val:Int)-↑(41*p+r:Nat)=b-47+↑(40-r+i.val:Nat) by
        dsimp [b];omega]
      exact a _ (by omega)
    rw [e]
    exact approachQuiet _ lt
  have e : watch (run x (41*p+r))=
      (fun i : Fin 9 => bit (94+10*(41*(p:Int)+r)+i.val)) := by
    funext i
    rw [watch_at,add]
    let j : Int := -1+i.val-↑(41*p+r:Nat)
    by_cases early : j<b-47
    · have clear := (Leg.travel .stayLeft lane).2 r lt j (by change j<b-47+2; omega)
      rw [clear,stock]
      apply bit.same
      dsimp [j]
      omega
    let k := (j-(b-47)).toNat
    have hi : k<45-r := by dsimp [k,j,b] at *;omega
    have use := a k (by omega)
    rw [show b-47+↑k=j by dsimp [k];omega,earlyBit r k lt hi] at use
    rw [use]
    apply bit.same
    dsimp [k,j,b] at *
    omega
  rw [e]
  exact stockQuiet _

theorem silent (h : Lane .left x 0 (606*n)) (lt : t<4141*n) :
    quiet (watch (run x t)) := by
  have e := before h (p:=t/41) (r:=t%41) (by omega) (by omega)
  rwa [Nat.div_add_mod] at e

end Rule30.Rotor.Front.Pair.Compass.Junction
