import Rule30.WatchMotion

/-!
Track a finite set of low words. Each pulse considers both possible
values of the next cell. A shift inserts known bits. Successful
checks hold for all continuations on the right.
-/
namespace Rule30.Watched.Control.Motion

open Store FeedRail
open Twelve.Quarter (Prefix)

def grow (limit : Nat) (p : Prefix) (op : Op) : Prefix :=
  match op with
  | .push n a => ⟨p.width+n,p.data.map (prepend n a)⟩
  | .pulse c =>
    let n := p.width
    let s := Banks.expand n c p.data
    if s.length≤limit then ⟨n,s⟩
    else ⟨n-1,Banks.compact (s.map (· % 2^(n-1)))⟩

theorem grow_ok {p : Prefix} {x : Nat} (h : p.has x) (limit : Nat) (op : Op) :
    (grow limit p op).has (op.update x) := by
  cases op with
  | push n a =>
    apply List.mem_map.mpr
    exact ⟨_,h,(combine rfl n a).symm⟩
  | pulse c =>
    have t := Banks.expanded (n:=p.width) (s:=p.data) h c
    simp only [grow,Op.update]
    split
    · exact t
    apply Banks.covered
    apply List.mem_map.mpr
    refine ⟨_,t,?_⟩
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.sub_le _ _))

def check (limit m : Nat) (test : Nat → Bool) : Program → Prefix → Bool
  | [],p => decide (m≤p.width) && p.data.all (fun z => test (z%2^m))
  | c::cs,p => decide (0<p.width) && p.data.all c.ok &&
      check limit m test cs (grow limit p c)

theorem sound {p : Prefix} {x limit m : Nat} {test : Nat → Bool} {cs : Program}
    (h : p.has x) (a : check limit m test cs p=true) :
    legal cs x=true ∧ test (result cs x%2^m)=true := by
  induction cs generalizing p x with
  | nil =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
    have b := a.2 _ h
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ a.1)] at b
    exact ⟨rfl,b⟩
  | cons c cs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
    have u := a.1.2 _ h
    have b : c.ok x=true := by
      cases c with
      | push => rfl
      | pulse e =>
        rw [Op.ok,initial x p.width 0 a.1.1]
        exact u
    rw [legal,b,Bool.true_and,result]
    exact ih (grow_ok h limit c) a.2

def pulses (n code : Nat) : Program :=
  (List.range n).map (fun i => .pulse (code.testBit i))

def triples (n : Nat) : Program :=
  (List.replicate n [Op.pulse false,Op.pulse true,Op.pulse true]).flatten

def stage (n code k p d : Nat) : Program :=
  pulses n code ++ .push (12*d+k) (Twelve.pack d p)::triples (10*d)

end Rule30.Watched.Control.Motion
