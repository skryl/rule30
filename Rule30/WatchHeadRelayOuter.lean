import Rule30.WatchHeadRelayGate

/-!
A second active copy shares the program prefix and includes a
self-delimited arbitrary input. It sits to the left of the first
copy and all program gates retain their fixed coordinates.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan (Target)
open HeadRom (Deck)
open Ruler (frame)
open HeadBeacon (mount)

def payload (p : Target) (u : Word) := track p++HeadBeacon.store false u

def shell (p : Target) (d : Deck) : Row :=
  fun j => HeadBeacon.seed (track p) d (j-↑(depth (length p)))

def seed (p : Target) (u : Word) (d : Deck) : Row :=
  fun j => mount (payload p u) (shell p d) (j+↑(depth (length p)))

def edge (p : Target) (u : Word) (t : Nat) :=
  HeadBeacon.tip (payload p u) t-↑(depth (length p))

theorem payloadLength (p : Target) (u : Word) :
    (payload p u).length=capacity (length p)+(2*u.length+2) := by
  rw [payload,List.length_append,trackLength,HeadBeacon.size]

theorem widthMono {a b : Nat} (h : a≤b) : Fanout.width a≤Fanout.width b := by
  cases a with
  | zero =>
    have := Fanout.room b
    rw [Fanout.width]
    omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      rw [Fanout.width,Fanout.width]
      by_cases e : a=b
      · subst b;exact Nat.le_refl _
      have := Counter.increasing (by omega : a<b);omega

theorem orderMono {a b : Nat} (h : a≤b) : HeadBeacon.order a≤HeadBeacon.order b := by
  have g := widthMono h
  have f : (Fanout.width a+4).log2≤(Fanout.width b+4).log2 := by
    apply (Nat.le_log2 (by omega)).mpr
    exact Nat.le_trans (Nat.log2_self_le (by omega)) (by omega)
  unfold HeadBeacon.order;omega

theorem translated (p : Target) (u : Word) (d : Deck) (t : Nat) (j : Int) :
    frame (seed p u d) t j=
      frame (mount (payload p u) (shell p d)) t (j+↑(depth (length p))) := by
  induction t generalizing j with
  | zero => rw [Ruler.origin,Ruler.origin];rfl
  | succ t ih =>
    rw [HeadPilot.tick,HeadPilot.tick,ih,ih,ih,
      show j+1+↑(depth (length p))=j+↑(depth (length p))+1 by omega,
      show j+2+↑(depth (length p))=j+↑(depth (length p))+2 by omega]

theorem edgeAt (p : Target) (u : Word) (d : Deck) (t : Nat) :
    Center.Edge (frame (seed p u d) t) (edge p u t) := by
  have h := HeadBeacon.edge (payload p u) (shell p d) t
  constructor
  · rw [translated,edge,Int.sub_add_cancel];exact h.1
  intro j a
  rw [translated]
  exact h.2 _ (by unfold edge at a;omega)

theorem inner (p : Target) (u : Word) (d : Deck) (t : Nat)
    (j : Int) (a : -↑(depth (length p))-4≤j) :
    frame (seed p u d) t j=frame (HeadBeacon.seed (track p) d) t j := by
  apply Ruler.same _ _ _ a
  intro k h
  rw [seed,HeadBeacon.mount,if_neg (by omega),shell,Int.add_sub_cancel]

theorem duplicate (p : Target) (u : Word) (k t : Nat) (h : k<capacity (length p)) :
    HeadBeacon.status (payload p u) k t=HeadBeacon.status (track p) k t :=
  extendsRight _ _ _ _ (by rw [trackLength];exact h)

theorem saved (p : Target) (u : Word) (d : Deck) (s n : Nat)
    (a : n≤(payload p u).length) :
    HeadBeacon.decode (fun j => frame (seed p u d) (s+1) (j-↑(depth (length p))))
      (HeadBeacon.tip (payload p u) (s+1)) n=(payload p u).take n := by
  have e : (fun j => frame (seed p u d) (s+1) (j-↑(depth (length p))))=
      frame (mount (payload p u) (shell p d)) (s+1) := by
    funext j
    rw [translated,Int.sub_add_cancel]
  rw [e]
  exact HeadBeacon.decoded _ _ _ _ a

end Rule30.HeadRelay
