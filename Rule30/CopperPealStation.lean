import Rule30.CopperPealRotor

/-! The detector reads all ticks at one fixed column or a fixed spatial word. Each accepted cycle supplies four actual highs at site zero. -/
namespace Rule30.Copper.Peal
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def seed (a b c : Bool) (e : Row) := install program (start a b c) e
def contact (j : Nat) := period*(j+1)
def date (n : Nat) := moment (40*n+39)
def fires (x : Row) (t : Nat) := lamp.fires (run x t)

theorem outer : ∃u r : Nat, 0<r ∧ ∀a b c e,∀i≤(-1:Int)-u,
    seed a b c e (i-r)=seed a b c e i := by
  obtain ⟨u,r,g,d⟩ := repeated.west
  exact ⟨u,r,g,fun _ _ _ _ => d _ _⟩

variable (a b c : Bool) (e : Row)

theorem right {i : Int} (h : 2<i) : seed a b c e i=e i := by
  rw [seed,install,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem pins : seed a b c e 2=(!a) ∧ seed a b c e 1=(!b) ∧ seed a b c e 0=(!c) := by
  obtain ⟨x,y,z⟩ := Register.cells (install.station program (start a b c) e).2
  exact ⟨z,y,x⟩

theorem history (j : Nat) :
    (start a b c).history program 0 (j+1)=state (a && b && c) j := by
  induction j with
  | zero => exact load _ _ _
  | succ j ih => rw [Register.history,ih,Nat.zero_add,update]

theorem back (j : Nat) : Station (run (seed a b c e) (contact j)) program (j+1)
    (state (a && b && c) j) := by
  have h := (install.station program (start a b c) e).each (j+1)
  rw [history,Nat.zero_add] at h
  exact h

theorem head (j : Nat) :
    run (seed a b c e) (contact j) 0=true ↔ a=true ∧ b=true ∧ c=true ∧ slots j := by
  rw [(Register.cells (back a b c e j).2).1,raw]
  simp only [Bool.and_eq_true,and_assoc]

theorem signal (t : Nat) :
    fires (seed a b c e) t ↔ a=true ∧ b=true ∧ c=true ∧ ∃n,t=date n := by
  rw [fires,seed,(install.station program (start a b c) e).detect]
  simp only [history,event,Bool.and_eq_true]
  constructor
  · rintro ⟨k,rfl,⟨⟨u,v⟩,w⟩,l⟩
    exact ⟨u,v,w,k/40,by unfold date;congr 1;omega⟩
  rintro ⟨u,v,w,n,rfl⟩
  exact ⟨_,rfl,⟨⟨u,v⟩,w⟩,by omega⟩

theorem single (t : Nat) :
    watch (seed a b c e) t ↔ fires (seed a b c e) t := by
  rw [fires,seed,(install.station program (start a b c) e).detect,
    (install.station program (start a b c) e).sounded]

theorem dates (n : Nat) : date n=518633+530800*n := by
  unfold date moment period
  omega

theorem gate (n : Nat) :
    fires (seed a b c e) (date n) ↔
      run (seed a b c e) (contact (40*n)) 0=true ∧
      run (seed a b c e) (contact (40*n+10)) 0=true ∧
      run (seed a b c e) (contact (40*n+20)) 0=true := by
  rw [signal,head,head,head]
  simp only [slots,show (40*n)%40=0 by omega,show (40*n+10)%40=10 by omega,
    show (40*n+20)%40=20 by omega]
  have : ∃m,date n=date m := ⟨n,rfl⟩
  simp [this]

theorem loaded (j : Nat) (P : Word) :
    run (seed a b c e) (contact j) 0=true ↔
      a=true ∧ b=true ∧ c=true ∧ Track.High (Track.Latch.seed P) j := by
  rw [head,Track.Latch.high_iff]
  rfl

end Rule30.Copper.Peal
