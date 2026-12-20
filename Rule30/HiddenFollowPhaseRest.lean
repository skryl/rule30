import Rule30.HiddenFollowPhaseTapOrbit

/-!
A shorter identity section of width 246. Its cold western edge is
24 phases ahead of its eastern edge, and the pulse crosses it in
180 ticks in any of the three states.
-/
namespace Rule30.HiddenFollow.Phase.Rest
open HiddenTile
open TagRelay.Sixteen
open Plan.Packed (join)
open Ruler (frame)

def layer : Nat → Nat
  | 0 => 0x29904da9eb125df2a1d115485fa2ca1cd61b78c91ee9f49a096d4535e6225d
  | t+1 => HiddenTile.tick (2^246*pair t+layer t)%2^246

def body (p : Nat) := layer (p%34)

def Quiet (x : Row) (j : Int) (p : Nat) := Strip x (j-246) 246 (body p)

def start (s : State) := join 1 246 (body s.phase) s.code

def accepts (s : State) (proof : Nat) :=
  clear 180 (s.phase+24) (start s) &&
    Ending.check s.width s.code 180 (246+s.width) (start s) 0xffffffffffffffff proof

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem cycle : ∀ p : Fin 34,
    body p.val<2^246 ∧ eff (body p.val)=pair (p.val+24) ∧
    ∀ q : Fin 4, eff q.val=pair p.val →
      HiddenTile.tick (2^246*q.val+body p.val)%2^246=body (p.val+1) := by
  decide +kernel

theorem parts (p : Nat) :
    body p<2^246 ∧ eff (body p)=pair (p+24) ∧
    ∀ q : Fin 4, eff q.val=pair p →
      HiddenTile.tick (2^246*q.val+body p)%2^246=body (p+1) := by
  have e := cycle ⟨p%34,by omega⟩
  dsimp only [body,pair] at e ⊢
  rw [Nat.mod_mod,show (p%34+24)%34=(p+24)%34 by omega,
    show (p%34+1)%34=(p+1)%34 by omega] at e
  exact e

variable {x : Row} {j : Int} {p t : Nat}

theorem Quiet.west (h : Quiet x j p) : Border x (j-246) (p+24) :=
  ⟨body p,fun i l => h i (by omega),(parts p).2.1⟩

theorem Quiet.next (h : Quiet (frame x t) j p) (e : Border (frame x t) j p) :
    Quiet (frame x (t+1)) j (p+1) := by
  obtain ⟨q,u,v⟩ := e.small
  have w := Pace.join h u (parts p).1
  exact w.next.trim (by decide) ((parts p).2.2 q v)

end Rule30.HiddenFollow.Phase.Rest
