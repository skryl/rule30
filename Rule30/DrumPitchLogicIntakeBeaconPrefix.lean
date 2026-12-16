import Rule30.DrumPitchLogicIntakeBeacon
import Rule30.DrumPitchLogicIntakeGuard

/-! Read an actual western command tape as a packed bit word. The
certificate can be checked forwards, one turn at a time. Left
permutivity proves uniqueness, avoiding reduction of the inverse fill. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Beacon
open DrumMirror.Rail (Tape)
open Packet Plan.Packed
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def check : List Nat → Nat → Bool
  | [],_ => true
  | q::qs,v =>
    let n := 19*qs.length
    agree 19 (v >>> n) q && check qs (evolve (v &&& ones (n+19)) 13)

private theorem descend {x y : Row} {n q z : Nat}
    (a : Has x (-19) 19 q) (b : Has y (-19) 19 q) (r : ∀i,0≤i → x i=y i)
    (c : Has (run x 13) (-↑n-6) n z) (d : Has (run y 13) (-↑n-6) n z)
    (j : Int) (l : -↑n-19≤j) : x j=y j := by
  have aux (k : Nat) (h : k≤n) : ∀i : Int,-(k:Int)-19≤i → x i=y i := by
    induction k with
    | zero =>
      intro i hi
      by_cases e : 0≤i
      · exact r _ e
      have u := (a (i+19).toNat (by omega)).symm.trans (b _ (by omega))
      rwa [show (-19:Int)+↑(i+19).toNat=i by omega] at u
    | succ k ih =>
      intro i hi
      have w := ih (by omega)
      by_cases e : -(k:Int)-19≤i
      · exact w _ e
      have u := (c (n-k-1) (by omega)).symm.trans (d _ (by omega))
      rw [show -↑n-6+↑(n-k-1:Nat)=(i+13:Int) by omega] at u
      have v := Routing.Op.edge x y 13 (i+13) (fun j hj => w j (by omega))
      rw [u,show i+13-↑(13:Nat)=i by omega] at v
      exact (show ∀ p q r : Bool, (p ^^ p)=(q ^^ r) → q=r by decide) _ _ _ v
  exact aux n (Nat.le_refl _) j l

theorem recover {qs : List Nat} {x : Row} {v : Nat} (h : Tape x qs)
    (ok : qs.all safe=true) (e : check qs v=true) :
    Has x (-↑(19*qs.length:Nat)) (19*qs.length) v := by
  induction qs generalizing x v with
  | nil => intro i hi;rw [List.length_nil] at hi;omega
  | cons q qs ih =>
    let n := 19*qs.length
    let X : Row := fun i => if i<0 then x i else false
    let Y : Row := fun i => if i<0 then v.testBit (i+↑n+19).toNat else false
    have tx : Tape X (q::qs) := fun i a b => (if_pos b).trans (h i a b)
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [check,Bool.and_eq_true] at e
    obtain ⟨u,w⟩ := tx.next ok.1
    have ty : Has Y (-19) 19 (v >>> n) := by
      intro i hi
      rw [Nat.testBit_shiftRight]
      unfold Y
      rw [if_pos (by omega),show ((-19:Int)+↑i+↑n+19).toNat=n+i by omega]
    have py : Has Y (-↑n-19) (n+19+7) (v &&& ones (n+19)) := by
      intro i hi
      rw [Nat.testBit_and,ones_bit]
      unfold Y
      by_cases b : i<n+19
      · rw [if_pos (by omega),show (-↑n-19+↑i+↑n+19:Int).toNat=i by omega,
          decide_eq_true b,Bool.and_true]
      rw [if_neg (by omega),decide_eq_false b,Bool.and_false]
    have cy := py.after (m:=n) 13 (by omega)
    rw [show -↑n-19+↑(13:Nat)=(-↑n-6:Int) by omega] at cy
    have cx : Has (run X 13) (-↑n-6) n (evolve (v &&& ones (n+19)) 13) := by
      intro i hi
      have p := ih w ok.2 e.2 i hi
      rw [Recurrent.frame] at p
      exact p.trans (East.sameSite (by omega) (by unfold n;omega))
    have eq := descend u (ty.replace (Nat.le_refl _) e.1)
      (fun j hj => by unfold X Y;rw [if_neg (by omega),if_neg (by omega)]) cx cy
    rw [List.length_cons,show 19*(qs.length+1)=n+19 by unfold n;omega]
    intro i hi
    have p := eq (-↑(n+19:Nat)+↑i) (by omega)
    unfold X Y at p
    rw [if_pos (by omega),if_pos (by omega),
      show (-↑(n+19:Nat)+↑i+↑n+19:Int).toNat=i by omega] at p
    exact p.symm

def header : Nat := 0x955623260bb38e
def three : Nat := 0x255588c982ece3a72557035fc0c80ab162cf233b877


theorem guardOne : (stock 1).all safe=true := by
  apply Two.Feedback.Control.Dense.Batch.guarded
  decide +kernel
theorem guardThree : (stock 3).all safe=true := by
  have g : (cmd 11).all safe=true := by
    have u := guardOne
    rwa [stock,stock,List.append_nil] at u
  rw [stock,stock,List.all_append,List.all_append,g,guardOne]
  rfl
theorem checkOne : check (stock 1) header=true := by decide +kernel
theorem checkThree : check (stock 3) three=true := by decide +kernel

theorem shorter {x : Row} (h : Tape x (stock 1)) : Has x (-57) 57 header :=
  recover (qs:=stock 1) (v:=header) h guardOne checkOne

theorem longer {x : Row} (h : Tape x (stock 3)) : Has x (-171) 171 three :=
  recover (qs:=stock 3) (v:=three) h guardThree checkThree

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Beacon
