import Rule30.CopperGuardSentinelVisit

/-!
A diagnostic flip exactly at a visited launch changes the
comparison and destroys every original live guard parse. The
clock also supplies arbitrarily late false reports if launch
authentication is omitted.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program halted)
open CopperGuard (altered)
open Queue.Flare.Focus.Path (live state)

variable (p : Program) (w : Word)

def history (z : Nat → Row) (i u : Nat) :=
  z (whenAt p w u) (ray p w i+↑(whenAt p w u))
def edited (i : Nat) := altered (seed p w) (whenAt p w (strobe p w i)) (ray p w i)

theorem switch (i : Nat) (e : live p w i) :
    let z := edited p w i
    let n := strobe p w i
    let r := reference p w i
    history p w z i r=bit p w i r ∧
    history p w z i n=(!bit p w i n) ∧
    (history p w z i n=history p w z i r ↔ ¬halted (state p w i)) := by
  have a : history p w (edited p w i) i (reference p w i)=bit p w i (reference p w i) := by
    rw [history,edited,altered,if_pos (earlier p w i e)];rfl
  have b : history p w (edited p w i) i (strobe p w i)=(!bit p w i (strobe p w i)) := by
    rw [history,edited,altered,if_neg (Nat.lt_irrefl _),Nat.sub_self,run,Copper.flip,if_pos rfl]
    rfl
  refine ⟨a,b,?_⟩
  rw [a,b,←atLaunch p w i e,report]
  cases bit p w i (strobe p w i) <;> cases bit p w i (reference p w i) <;> decide

def filmEdit (i : Nat) : Row := fun z =>
  let t := whenAt p w (strobe p w i)
  edited p w i t (z-(socket p w).station+↑t)

theorem veto (i : Nat) (e : live p w (i+1)) (k : Nat) (v : Word) :
    ¬Queue.Binary.parse (carrier p w) (socket p w).width (filmEdit p w i) k (false::v)=true := by
  have a := date p w i (fun j h => e j (by omega))
  have h : (state p w i).tape≠[] := e i (by omega)
  obtain ⟨u,z⟩ : ∃u, packed (state p w i).tape=false::u := by
    cases g : (state p w i).tape
    · contradiction
    exact ⟨_,rfl⟩
  rw [z] at a
  apply Queue.Binary.noHead a
  rw [←real]
  constructor
  · exact (show history p w (edited p w i) i (strobe p w i)≠bit p w i (strobe p w i) by
      rw [(switch p w i (fun j l => e j (by omega))).2.1]
      simp)
  intro j l
  rw [filmEdit,edited,altered,if_neg (Nat.lt_irrefl _),Nat.sub_self,run,Copper.flip,
    if_neg (by unfold ray;omega)]
  rfl

theorem counterfeit (i limit : Nat) :
    ∃ u>limit, report p w i u ∧ ¬Visit p w (key p w i) u := by
  let m := limit+strobe p w i+1
  let u := reference p w i+2^(key p w i+1)*(2*m)
  have a : 2*m≤2^(key p w i+1)*(2*m) :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have e : strobe p w i<u := by unfold u;unfold m at *;omega
  refine ⟨u,by unfold u;unfold m at *;omega,?_,?_⟩
  · rw [report,read,read,sample,sample]
    unfold u
    rw [(carrier p w).stride,decide_eq_false (by omega),Bool.xor_false]
  intro h
  exact (Nat.ne_of_lt e) ((command p w i u).mp h).2.symm

end Rule30.Copper.GuardSentinel
