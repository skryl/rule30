import Rule30.CompassBellCrestFocusShield

/-!
A one-cell branch at the command boundary. The branch carries
a literal bit across several sites before the alarm. Both possible
completions of each moving boundary are checked at each tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
open Packet Plan.Packed

def route (v : Bool) : Nat → List Nat
  | 0 => if v then [4, 20, 52] else [28, 60]
  | 1 => if v then [14, 22, 46, 54] else [6, 38]
  | 2 => if v then [18, 34, 50] else [10, 42, 58]
  | 3 => if v then [30, 54, 62] else [10, 26, 42, 58]
  | 4 => if v then [3, 19, 35] else [11, 27, 43, 59]
  | 5 => if v then [4, 28, 36, 52, 60] else [8, 24, 40, 56]
  | 6 => if v then [6, 14, 22, 38, 46, 62] else [12, 28, 44, 60]
  | 7 => if v then [2, 10, 18, 34, 42, 50, 58] else [7, 23, 39, 55]
  | 8 => if v then [6, 10, 26, 30, 38, 42, 54, 58, 62] else [8, 16, 40, 48, 56]
  | 9 => if v then [2, 10, 18, 26, 34, 42, 58] else [13, 25, 29, 45, 57, 61]
  | 10 => if v then [6, 10, 26, 30, 38, 42, 54, 58, 62] else [4, 14, 20, 36, 46, 52]
  | 11 => if v then [3, 11, 19, 27, 35, 43, 59] else [14, 19, 22, 35, 46, 51, 54, 62]
  | _ => []

def Track (x : Row) (b : Int) (v : Bool) (t : Nat) :=
  ∃ z∈route v t,Has x (b+1) 6 z

def branch (x : Row) (b : Int) := !x (b+4)

theorem enter : ∀ w∈shield 0, ∀ a : Bool,
    5≤w.1 ∧ (route (!w.2.testBit 3) 0).any
      (fun z => Packet.agree 6 (join 1 w.1 w.2 a.toNat) z)=true := by
  decide +kernel

variable {x : Row} {b : Int} {j t : Nat} {v : Bool}

theorem Guard.enter (h : Guard x b 0) : Track x b (branch x b) 0 := by
  obtain ⟨w,q,e⟩ := h
  obtain ⟨l,p⟩ := Blind.enter _ q (x (b+1+↑w.1))
  obtain ⟨z,g,u⟩ := List.any_eq_true.mp p
  have f := e 3 (by omega)
  rw [show b+1+↑(3:Nat)=b+4 by omega] at f
  rw [branch,←f]
  exact ⟨z,g,(e.append (singleCell x _)).replace (by omega) u⟩

def advance (t z : Nat) (a : Bool) :=
  evolve (join 1 1 (clock t).toNat (join 1 6 z a.toNat)) 1 % 64

theorem links : ∀ v : Bool,∀ t : Fin 11,∀ z∈route v t.val,∀ a : Bool,
    advance t.val z a∈route v (t.val+1) := by decide +kernel

theorem Track.next (h : Track x b v t) (l : Lower x b t) (r : t<11) :
    Track (Rule30.step x) b v (t+1) := by
  obtain ⟨z,p,q⟩ := h
  refine ⟨_,links v ⟨t,r⟩ _ p (x (b+1+↑(6:Nat))),?_⟩
  have e := singleCell x b
  rw [l.current] at e
  have a := (e.append (q.append (singleCell x _))).after (m:=6) 1 (by decide)
  intro i u
  rw [advance,show 64=2^6 by decide,Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and]
  exact a _ u

theorem Guard.track (g : Guard x b 0) (h : Start x b) (r : t≤11) :
    Track (run x t) b (branch x b) t := by
  induction t with
  | zero => exact g.enter
  | succ t ih =>
    obtain ⟨_,w⟩ := stateAt h (h.extend (j:=0) (fun _ e => by omega) (t:=t) (by omega))
    exact (ih (by omega)).next w.1 r

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
