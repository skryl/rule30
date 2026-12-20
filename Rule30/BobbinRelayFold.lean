import Rule30.BobbinRelayFinite

/-!
Two leading N turns complete the first trial. Each data bit selects
the first of the next three opcodes. There is no branch in the
installer. The register decides whether that command is effective.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Finite
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Ivy.Fifo (Word line)
open HiddenTile.Fir (view)
open Quad.Command.BobbinStation.Bank
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

def commands : Word → Word
  | [] => []
  | d::w => d::false::false::commands w
def plan (w : Word) := false::false::commands w
def lead (w : Word) := view (Ring.setup false (Station.back false (control (plan w)))) (-2550)
def board (w : Word) (p q : Bool) := Gate.load (lead w) p q
def total (w : Word) (b : Bool) (k : Nat) := b || (w.take k).contains true
def stable (b : Bool) : Value := if b then 4 else 0
def stage (b d : Bool) : Value := if b then 4 else code d
def Joined (i : Value) (b : Bool) := i=code b ∨ (i=4 ∧ b=true)
def Fired (w : Word) (b : Bool) (t : Nat) :=
  ∃ k,k≤w.length ∧ total w b k=true ∧
    (t=Gate.stamp k ∨ t=Gate.stamp k+period ∨ (k<w.length ∧ t=Gate.stamp k+2*period))

variable {w : Word} {p q b d : Bool} {k j t : Nat} {i : Value}

theorem size (w : Word) : (plan w).length=3*w.length+2 := by
  have z : (commands w).length=3*w.length := by
    induction w with
    | nil => rfl
    | cons d w ih => simp [commands,ih];omega
  simp [plan,z]

theorem wired (w : Word) : Gate.Wired (lead w) false (control (plan w)) := by
  intro j _
  rw [lead,view,view,show (-2550:Int)+(2550+j)=j by omega]

theorem initial (w : Word) (p q : Bool) :
    Loaded (run (board w p q) 5525) (plan w) (code (p && q)) := by
  have h := Gate.restored (wired w) p q
  rw [Bool.false_xor] at h
  exact h

theorem step (g : Joined i b) (d : Bool) :
    Station.next false i=second b ∧
    Station.next false (Station.next false i)=stable b ∧
    Station.next d (Station.next false (Station.next false i))=stage b d ∧
    Joined (stage b d) (b || d) := by
  rcases g with rfl|⟨rfl,rfl⟩
  · cases b <;> cases d <;> simp [Joined,stage] <;> decide
  cases d <;> simp [Joined,stage] <;> decide

theorem firstTurn (g : Joined i b) (l : k≤w.length) :
    read (plan w) i (3*k+1)=second (total w b k) ∧
    read (plan w) i (3*k+2)=stable (total w b k) ∧
    (k<w.length → read (plan w) i (3*k+3)=stage (total w b k) (letter w k)) := by
  induction k generalizing i w b with
  | zero =>
    have u : total w b 0=b := by simp [total]
    have a := step g (letter w 0)
    rw [u]
    refine ⟨?_,?_,?_⟩
    · rw [plan,read,zero];exact a.1
    · rw [plan,read,read,zero];exact a.2.1
    intro h
    cases w with
    | nil => simp at h
    | cons d w => rw [plan,commands,read,read,read,zero];exact a.2.2.1
  | succ k ih =>
    cases w with
    | nil => simp at l
    | cons d w =>
      have a := step g d
      have e (n : Nat) : read (plan (d::w)) i (n+3)=read (plan w) (stage b d) n := by
        rw [plan,commands,read,read,read,a.2.2.1];rfl
      have z : total (d::w) b (k+1)=total w (b || d) k := by
        cases d <;> cases b <;> simp [total]
      rw [show 3*(k+1)+1=3*k+1+3 by omega,show 3*(k+1)+2=3*k+2+3 by omega,
        show 3*(k+1)+3=3*k+3+3 by omega,e,e,e,z]
      obtain ⟨r,f,c⟩ := ih a.2.2.2 (show k≤w.length by simpa using l)
      exact ⟨r,f,fun h => c (by simpa using h)⟩

theorem emitted (w : Word) (b : Bool) (t : Nat) :
    Report (plan w) (code b) 5525 t ↔ Fired w b t := by
  have a {j : Nat} (l : j≤w.length) := firstTurn (i:=code b) (b:=b) (w:=w) (.inl rfl) l
  have s (v : Bool) : second v=4 ↔ v=true := by cases v <;> decide
  have u (v : Bool) : stable v=4 ↔ v=true := by cases v <;> decide
  have z (v d : Bool) : stage v d=4 ↔ v=true := by cases v <;> cases d <;> decide
  rw [Report,size]
  constructor
  · rintro ⟨n,l,e,h⟩
    have p : 1≤n := by
      apply Decidable.byContradiction;intro r
      rw [show n=0 by omega,zero] at h
      cases b <;> contradiction
    let k := (n-1)/3
    have q : k≤w.length := by unfold k;omega
    obtain ⟨r,f,c⟩ := a q
    rcases (show n=3*k+1 ∨ n=3*k+2 ∨ (k<w.length ∧ n=3*k+3) by unfold k;omega)
      with g|g|⟨m,g⟩
    · rw [g,r] at h
      exact ⟨k,q,(s _).mp h,.inl (by unfold anchor period at e;unfold Gate.stamp;omega)⟩
    · rw [g,f] at h
      exact ⟨k,q,(u _).mp h,.inr (.inl (by unfold anchor period at e;unfold Gate.stamp period;omega))⟩
    rw [g,c m] at h
    exact ⟨k,q,(z _ _).mp h,.inr (.inr ⟨m,by unfold anchor period at e;unfold Gate.stamp period;omega⟩)⟩
  rintro ⟨k,l,h,e⟩
  obtain ⟨r,f,c⟩ := a l
  rcases e with e|e|⟨m,e⟩
  · exact ⟨3*k+1,by omega,by unfold Gate.stamp at e;unfold anchor period;omega,r.trans ((s _).mpr h)⟩
  · exact ⟨3*k+2,by omega,by unfold Gate.stamp period at e;unfold anchor period;omega,f.trans ((u _).mpr h)⟩
  exact ⟨3*k+3,by omega,by unfold Gate.stamp period at e;unfold anchor period;omega,(c m).trans ((z _ _).mpr h)⟩

theorem allTicks (w : Word) (p q : Bool) (t : Nat) :
    (found (board w p q) t ↔ Fired w (p && q) t) ∧
    (detector.fires (run (board w p q) t) ↔ Fired w (p && q) t) := by
  rw [←emitted]
  exact observe (initial w p q) (by decide) t

theorem outcome (w : Word) (p q : Bool) :
    (∃t,Fired w (p && q) t) ↔ Array.Source.answer w p q=true := by
  constructor
  · rintro ⟨_,_,_,a,_⟩
    rw [total,Bool.or_eq_true,List.contains_iff_mem] at a
    rw [Array.Source.answer,Bool.or_eq_true,List.contains_iff_mem]
    exact a.imp_right List.mem_of_mem_take
  intro a
  exact ⟨_,w.length,Nat.le_refl _,by rw [total,List.take_length];exact a,.inl rfl⟩

theorem physical (w : Word) (p q : Bool) :
    ((∃ t,line source (Array.Source.tape w p q) t=[]) ↔ detector.eventually (board w p q)) ∧
    ((∃ t,line source (Array.Source.tape w p q) t=[]) ↔ ∃ t,found (board w p q) t) := by
  rw [Array.Source.exhausts,←outcome]
  exact ⟨exists_congr fun t => (allTicks w p q t).2.symm,exists_congr fun t => (allTicks w p q t).1.symm⟩

end Rule30.ForwardLoom.Bobbin.Relay.Finite
