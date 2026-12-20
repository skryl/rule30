import Rule30.HiddenFollowPhaseTapCore

/-!
Cold sections with a different output period. The clocks describe the
effective eastern pair (first cell and OR of the first two cells).
No eastern continuation beyond the certified active prefix is assumed.
-/
namespace Rule30.LampStop.Octave.Half.Band
open HiddenFollow.Phase (eff)
open HiddenFollow.Phase.Tap (plane)
open HiddenTile (Strip tick)
open HiddenTile.Fir (view)
open Ruler (frame)
open Packet (Has evolve)
open Plan.Packed (update)
open TagRelay.Sixteen.Ending (check begin)

abbrev Clock := Nat → Nat

def Pair (c : Clock) (x : Row) (j : Int) (t : Nat) :=
  ∃q,Strip x j 2 q ∧ eff q=c t
def Idle (c : Clock) (x : Row) (j : Int) (t : Nat) :=
  ∀r,r<t → Pair c (frame x r) j r

def Flight (c : Clock) (x : Row) (j : Int) (t n v : Nat) :=
  Idle c x j t ∧ Strip (frame x t) j n v

def Layer (u : Clock) (n seed : Nat) : Nat → Nat
  | 0 => seed
  | t+1 => tick (2^n*u t+Layer u n seed t)%2^n

def Clear (c : Clock) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,t,a => decide (eff a=c t) && Clear c n (t+1) (update 1 a)

def Valid (c : Clock) (t r n a k v cert : Nat) :=
  Clear c r t a && check k v r n a 0xffffffffffffffff cert

variable {u c : Clock} {x : Row} {j : Int} {t n m k a b v r f s : Nat}

theorem Pair.small (h : Pair c x j t) :
    ∃q : Fin 4,Strip x j 2 q.val ∧ eff q.val=c t := by
  obtain ⟨z,l,e⟩ := h
  refine ⟨⟨z%4,by omega⟩,l.trim (Nat.le_refl _) rfl,?_⟩
  dsimp only
  rw [←e,eff,eff,Nat.mod_mod,show z%4%2=z%2 by omega]

theorem idle {vAt : Nat → Nat} (l : 2≤n) (step : ∀i,
    vAt i<2^n ∧ eff (vAt i)=c i ∧
      ∀q : Fin 4,eff q.val=u i → tick (2^n*q.val+vAt i)%2^n=vAt (i+1))
    (w : Strip x (j-↑n) n (vAt 0)) (h : Idle u x j t) :
    Strip (frame x t) (j-↑n) n (vAt t) ∧ Idle c x (j-↑n) t := by
  induction t with
  | zero => rw [Ruler.origin];exact ⟨w,fun i d => by omega⟩
  | succ t ih =>
    obtain ⟨y,z⟩ := ih (fun i d => h i (by omega))
    obtain ⟨a,b,g⟩ := step t
    obtain ⟨q,i,e⟩ := (h t (by omega)).small
    constructor
    · exact (HiddenTile.Pace.join y i a).next.trim (by omega) (g q e)
    intro f p
    by_cases k : f<t
    · exact z f k
    rw [show f=t by omega]
    exact ⟨_,fun i d => y i (by omega),b⟩

theorem clearing (h : Clear c n t a=true) (l : r<n) :
    eff (evolve a r)=c (t+r) := by
  induction n generalizing t r a with
  | zero => omega
  | succ n ih =>
    rw [Clear,Bool.and_eq_true,decide_eq_true_eq] at h
    cases r with
    | zero => exact h.1
    | succ r =>
      rw [evolve,show t+(r+1)=t+1+r by omega]
      exact ih h.2 (by omega)

theorem flight (w : Idle c x j t) (g : Strip (frame x t) j n a)
    (e : Valid c s r n a k v f=true)
    (l : ∀i,c (s+i)=c (t+i)) :
    Flight c x j (t+r) k v := by
  have y : Has (view (frame x t) j) 0 n a := by
    intro i d
    rw [view,Int.zero_add]
    exact (g i d).symm
  rw [Valid,Bool.and_eq_true] at e
  obtain ⟨p,z⟩ := (begin y).advance e.2
  rw [plane] at p
  constructor
  · intro i d
    by_cases k : i<t
    · exact w i k
    rw [show i=t+(i-t) by omega,Ruler.add]
    refine ⟨_,?_,(clearing e.1 (by omega : i-t<r)).trans (l _)⟩
    intro b w
    have q := z (i-t) (by omega) b w
    rw [plane] at q
    exact q
  rw [Ruler.add]
  intro i d
  have q := p i d
  rw [Int.zero_add] at q
  exact q.symm

end Rule30.LampStop.Octave.Half.Band
