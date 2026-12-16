import Rule30.CopperGuardOrdinal

/-!
A diagnostic veto at any point on the data ray up to the decision.
The physical observation sites and trial start remain those of the
clean run. No change is used to produce a positive observation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Siren (after)
open Plan (Target)
open Queue (panel)
open Copper (lag site)

def altered (x : Row) (t : Nat) (r : Int) (i : Nat) :=
  if i<t then run x i else run (Copper.flip (run x t) (r+↑t)) (i-t)

def record (z : Nat → Row) (T : Nat) (c : Int) :=
  ∃ k, z (T+k) (c+1)=true ∧ (∀ i<k, z (T+i) (c+1)=false) ∧
    z (T+(k+1)) c=true ∧ z (T+(k+2)) c=true

theorem clean (x : Row) (T : Nat) (c : Int) :
    record (run x) T c ↔ Knock (run x T) c := by
  simp only [record,Knock,FirstRight,run_add,and_assoc]

theorem along (x : Row) (t : Nat) (r : Int) (i : Nat) (h : t≤i) :
    Rightmost (altered x t r i) (run x i) (r+↑i) := by
  have a : Rightmost (Copper.flip (run x t) (r+↑t)) (run x t) (r+↑t) := by
    refine ⟨by simp [Copper.flip],?_⟩
    intro j l
    rw [Copper.flip,if_neg (by omega)]
  have f := a.after (i-t)
  rw [←run_add,Nat.add_sub_of_le h,show r+↑t+↑(i-t)=r+↑i by omega] at f
  rw [altered,if_neg (by omega)]
  exact f

theorem corner (x : Row) (T : Nat) (c : Int) (k d : Nat) (r : Int)
    (a : FirstRight (run x T) c k) (b : k<d) (u : d≤k+2)
    (e : r+↑(T+d)=c) (g : Knock (run x T) c) (t : Nat) (l : t≤T+d) :
    ¬record (altered x t r) T c := by
  have y (i : Nat) (w : i≤k) :
      altered x t r (T+i) (c+1)=run (run x T) i (c+1) := by
    rw [←run_add]
    by_cases h : T+i<t
    · rw [altered,if_pos h]
    exact (along x t r _ (by omega)).2 _ (by omega)
  rintro ⟨j,p,q,f,z⟩
  have h : j=k := by
    by_cases w : j<k
    · rw [y _ (by omega),a.2 _ w] at p;contradiction
    by_cases v : k<j
    · have m := q k v
      rw [y _ (by omega),a.1] at m;contradiction
    omega
  subst j
  obtain ⟨i,o,v,w⟩ := g
  obtain rfl := o.unique a
  have d0 := (along x t r _ l).1
  rw [e,run_add x T d] at d0
  rcases (show d=i+1 ∨ d=i+2 by omega) with rfl|rfl
  · exact d0 (f.trans v.symm)
  exact d0 (z.trans w.symm)

theorem vetoRing (p : Target) (w : Word) {m t n : Nat}
    (h : At p w (4*m) t) (g : Ring p w m t n) :
    let q := panel (target p).prog
    let T := startTime p m t n
    let r := q.tap (12*m+1)
    let d := lag q (12*m+1)
    ∀ i≤T+d, ¬record (altered (input p w) i r) T (center p m t n) := by
  let q := panel (target p).prog
  let j := 12*m+1
  let T := startTime p m t n
  obtain ⟨_,u,e⟩ := packets p w m
  have b : (after (start p w) (4*m)).tape=render u := by rw [e];rfl
  have l : 2≤q.distance j := Nat.le_trans (by omega) (ahead q (12*m))
  have z : q.clear j (Ruler.frame (input p w) T)=true := by
    rw [show T=t+test q (12*m) n from rfl,Ruler.add,atPacket p w h,b]
    exact (readout q _ _ _).1
  have a : FirstRight (run (input p w) T) (center p m t n) (opening q j) := by
    simpa only [FirstRight,shiftRun,center,T,j,q,Int.add_right_comm] using (clocked q j z l).1
  have f : q.tap j+↑(T+lag q j)=center p m t n := by
    change _=site q j+↑T
    have := (q.geometry j).2.1
    unfold site lag;omega
  exact corner _ T _ (opening q j) (lag q j) (q.tap j) a (by unfold opening lag;omega) (by unfold opening lag;omega) f g

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
