import Rule30.DoubleRelayBobbinTrackLatchEdgeBudgetScript
import Rule30.DoubleRelayBobbinTrackLatchEdgeErase

/-! For every k, some k isolated omissions on any nonhalting Script
input give k distinct matches. A listener that rings at k instead of
k+1 would be unsound even if loss is forbidden for a long prefix. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Budget
set_option Elab.async false

open Window (without)
variable {f : Nat → Prop} {lit : Bool} {g : Nat → Bool} {xs : List Nat}
    {a b n k bound gap : Nat}

/-- One removable pulse, with bona fide neighbors. -/
def Cut (lit : Bool) (f : Nat → Prop) (a b c : Nat) :=
  TrackChime.adjacent f a b ∧ TrackChime.adjacent f b c ∧ c%7=(a+Duo.delta lit)%7

inductive Cuts (lit : Bool) (f : Nat → Prop) (bound gap : Nat) : List Nat → Nat → Prop where
  | empty : Cuts lit f bound gap [] 0
  | add {xs : List Nat} {t a b c : Nat} :
      Cuts lit f bound gap xs t → bound≤a → t+gap≤a → Cut lit f a b c →
        Cuts lit f bound gap (b::xs) (c+1)

theorem Cuts.control (r : Cuts lit f bound gap xs n) :
    (∀t,t∈xs → bound≤t ∧ t<n ∧ f t) ∧ xs.Pairwise (fun j i => i+gap<j) := by
  induction r with
  | empty => simp
  | @add xs t a b c _ u l e ih =>
    have y := e.1.2.1
    have z := e.2.1.2.1
    refine ⟨fun j p => ?_,List.pairwise_cons.mpr ⟨fun j m => ?_,ih.2⟩⟩
    · rcases List.mem_cons.mp p with rfl|r
      · exact ⟨by omega,by omega,e.1.2.2.1⟩
      obtain ⟨b,n,f⟩ := ih.1 j r
      exact ⟨b,by omega,f⟩
    have := (ih.1 j m).2.1
    omega

theorem Cuts.matches (r : Cuts lit f bound gap xs n)
    (h : ∀i,i<n → (heard g i ↔ f i ∧ i∉xs)) :
    Series lit (heard g) 0 xs.length n := by
  induction r with
  | empty => exact .empty
  | @add xs t a b c s _ l e ih =>
    have y := e.1.2.1
    have z := e.2.1.2.1
    have prior (i : Nat) (p : i<t) : heard g i ↔ f i ∧ i∉xs := by
      rw [h i (by omega),List.mem_cons,or_iff_right (show i≠b by omega)]
    have free (i : Nat) (p : t≤i) : i∉xs := by
      intro m
      have := (s.control.1 i m).2.1
      omega
    have q := Window.skip e.1 e.2.1
    rw [List.length_cons]
    refine (ih prior).add (a:=a) (by omega) ⟨⟨?_,q.2.1,?_,?_⟩,e.2.2⟩
    · rw [h a (by omega),List.mem_cons]
      exact ⟨q.1.1,fun d => d.elim q.1.2 (free a (by omega))⟩
    · rw [h c (by omega),List.mem_cons]
      exact ⟨q.2.2.1.1,fun d => d.elim q.2.2.1.2 (free c (by omega))⟩
    intro i u v w
    obtain ⟨m,d⟩ := (h i (by omega)).mp w
    exact q.2.2.2 i u v ⟨m,fun x => d (List.mem_cons.mpr (.inl x))⟩

theorem build (op : ∀i,∃a b c,i≤a ∧ Cut lit f a b c) (bound gap k : Nat) :
    ∃xs n,xs.length=k ∧ Cuts lit f bound gap xs n := by
  induction k with
  | zero => exact ⟨[],0,rfl,.empty⟩
  | succ k ih =>
    obtain ⟨xs,n,h,r⟩ := ih
    obtain ⟨a,b,c,u,g⟩ := op (bound+n+gap)
    exact ⟨b::xs,_,by rw [List.length_cons,h],r.add (by omega) (by omega) g⟩

theorem saturate (no : ¬Duo.pair lit f)
    (op : ∀i,∃a b c,i≤a ∧ Cut lit f a b c) (bound gap k : Nat) :
    ∃xs : List Nat,xs.length=k ∧ (∀t,t∈xs → bound≤t ∧ f t) ∧
      xs.Pairwise (fun j i => i+gap<j) ∧
      ∃g : Nat → Bool,(∀t,heard g t ↔ f t ∧ t∉xs) ∧
        ∃n,∀t,n≤t → score lit k g t=k := by
  classical
  obtain ⟨xs,n,u,r⟩ := build op bound gap k
  let g (t : Nat) := decide (f t ∧ t∉xs)
  have q (i : Nat) : heard g i ↔ f i ∧ i∉xs := by simp [heard,g]
  have feed : Feed f g 0 xs := by
    refine ⟨fun i y => ⟨Nat.zero_le _,((q i).mp y).1⟩,?_⟩
    intro i _ h z
    exact Classical.byContradiction (fun p => z ((q i).mpr ⟨h,p⟩))
  have keep : Feed (heard g) g 0 [] :=
    ⟨fun i y => ⟨Nat.zero_le _,y⟩,fun _ _ y z => False.elim (z y)⟩
  have upper (i : Nat) := Nat.le_trans (feed.false_count no k i) (spent_le xs i)
  have lower := keep.balance (r.matches (g:=g) (fun i _ => q i)) k
  rw [spent] at lower
  refine ⟨xs,u,fun i m => ⟨(r.control.1 i m).1,(r.control.1 i m).2.2⟩,r.control.2,
    g,q,n,fun t l => ?_⟩
  have := mono lit k g l
  have := upper t
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Budget

namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Script
open Budget (score heard)
set_option Elab.async false

theorem sharp {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (no : ¬Halts (Two.step q) (Two.stopped q) s) (lit : Bool) (d bound gap k : Nat) :
    let f := Duo.pulses P (word q s) lit d
    ∃xs : List Nat,xs.length=k ∧ (∀t,t∈xs → bound≤t ∧ f t) ∧
      xs.Pairwise (fun j i => i+gap<j) ∧
      ∃g : Nat → Bool,(∀t,heard g t ↔ f t ∧ t∉xs) ∧
        ∃n,∀t,n≤t → score lit k g t=k := by
  apply Budget.saturate (erase q s no lit d 0).1
  intro i
  obtain ⟨a,b,c,l,r,t,_,x,y⟩ := (erase q s no lit d i).2
  exact ⟨a,b,c,l,r,t,(Duo.shift_pair x).mpr y⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Script
