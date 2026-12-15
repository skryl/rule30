import Rule30.CompassSirenNext

/-!
The same test works at the current head of aligned packets.
Every genuine positive test follows a source mark. A mark gives
positive tests arbitrarily late.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren

open Pulse (Word)
open Queue (Panel body)
open Plan (Target)
open Ruler (frame)
open CTS (initial next)

def Blink (q : Panel) (x : Row) :=
  ∃ j, q.touch x j ∧ (j/3)%4=0 ∧ ∃ t, Response q x j t

theorem second (w : Word) :
    body w/16%2=1 ↔ w.tail.head?=some true := by
  cases w with
  | nil => decide +kernel
  | cons b w =>
    cases w with
    | nil => cases b <;> decide +kernel
    | cons c v =>
      rw [body,body]
      cases b <;> cases c <;> simp [Bool.toNat] <;> omega

theorem indicator (q : Panel) (j : Nat) (w : Word) :
    Blink q (q.deck j w) ↔ (j/3)%4=0 ∧ w.tail.head?=some true := by
  have f := reads q j [] w
  rw [List.nil_append,Queue.limit,List.length_nil,Nat.mul_zero,Nat.add_zero,second] at f
  constructor
  · rintro ⟨k,h,b,g⟩
    have := q.unique h (q.touched j w)
    subst k
    exact ⟨b,f.mp g⟩
  rintro ⟨b,g⟩
  exact ⟨j,q.touched ..,b,f.mpr g⟩

theorem slot (p : Target) (c : CTS.Config (target p).prog) (x : Row)
    (h : Queue.State c x) :
    Blink (Queue.panel (target p).prog) x ↔
      c.phase.val%4=0 ∧ c.tape.tail.head?=some true := by
  obtain ⟨j,g,rfl⟩ := h
  rw [g,Queue.install,indicator]
  have d : 4 ∣ (target p).prog.size := ⟨p.prog.size,rfl⟩
  change _ ↔ (((j/3)%(target p).prog.size)%4=0 ∧ _)
  rw [Nat.mod_mod_of_dvd _ d]

theorem blocks (p : Target) (j : Nat) (u : Tape) (n : Nat) :
    ∃ k v, after (packet p j u) (4*n)=packet p k v := by
  induction n generalizing j u with
  | zero => exact ⟨j,u,rfl⟩
  | succ n ih =>
    cases u with
    | nil => exact ⟨j,[],freeze rfl _⟩
    | cons a u =>
      rw [show 4*(n+1)=4+4*n by omega,add _ 4,cycle]
      exact ih _ _

theorem aligned (p : Target) (w : Word) (m : Nat)
    (phase : (after (start p w) m).phase.val%4=0)
    (bit : (after (start p w) m).tape.tail.head?=some true) :
    ∃ v : Word, (after (start p w) m).tape=flag++v := by
  have h : (after (start p w) m).tape≠[] := by
    intro f
    rw [f] at bit
    contradiction
  rw [start,Seal.begin,after] at h phase
  obtain ⟨_,v,_,_,e⟩ := Seal.prior h
  rw [e,Nat.zero_add] at phase
  have d : 4 ∣ (target p).prog.size := ⟨p.prog.size,rfl⟩
  change m%(target p).prog.size%4=0 at phase
  rw [Nat.mod_mod_of_dvd _ d] at phase
  obtain ⟨n,rfl⟩ := Nat.dvd_of_mod_eq_zero phase
  obtain ⟨k,u,f⟩ := blocks p 0 (plain w) n
  rw [source,f] at bit ⊢
  cases u with
  | nil => simp [packet,Seal.state,render] at bit
  | cons a u =>
    cases a with
    | none => exact ⟨render u,rfl⟩
    | some b => simp [packet,Seal.state,render,letter] at bit

theorem previous (p : Target) (w : Word) (m t : Nat)
    (g : At p w m t) (f : Blink (Queue.panel (target p).prog) (frame (input p w) t)) :
    ∃ i, 4*i<m ∧ p.marked (after (initial p.prog w) i) := by
  obtain ⟨a,b⟩ := (slot p _ _ (sound (ready p w) g).2).mp f
  obtain ⟨v,e⟩ := aligned p w m a b
  rw [←onset,test,e]
  exact beacon [] v

theorem recurring (p : Target) (w : Word) (h : Halts next p.marked (initial p.prog w))
    (n : Nat) : ∃ m≥4*n, ∃ t≥m, At p w m t ∧
      Blink (Queue.panel (target p).prog) (frame (input p w) t) := by
  obtain ⟨m,a,j,v,g⟩ := growth p w h n
  obtain ⟨k,e⟩ : ∃ k, 2^n=k+1 := ⟨2^n-1,by have := Nat.two_pow_pos n;omega⟩
  rw [e,more,List.cons_append] at g
  have live : (after (start p w) m).tape≠[] := by rw [g];exact List.cons_ne_nil _ _
  obtain ⟨t,r⟩ := complete (ready p w) live
  obtain ⟨b,y⟩ := sound (ready p w) r
  refine ⟨m,a,t,b,r,(slot p _ _ y).mpr ?_⟩
  rw [g]
  refine ⟨?_,rfl⟩
  change (Bell.phase (target p) (4*j)).val%4=0
  rw [scaled];omega

theorem detectsBlink (p : Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
    ∃ m t, At p w m t ∧ Blink (Queue.panel (target p).prog) (frame (input p w) t) := by
  constructor
  · intro h
    obtain ⟨m,_,t,_,a,f⟩ := recurring p w h 0
    exact ⟨m,t,a,f⟩
  rintro ⟨m,t,a,f⟩
  obtain ⟨i,_,g⟩ := previous p w m t a f
  exact ⟨i,g⟩

end Rule30.Rotor.Front.Pair.Compass.Siren
