import Rule30.QuickStopCadenceDuetSignal

/-! A single vertical column suffices for the moving queue. The stationary site-3 trace identifies command boundaries until and including the empty tape. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duet

open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Watched.Control.Motion.Vault.Ray (walk)
open Duplex (shifted)

def sampleColumn (f : Nat → Bool) := (f 0).toNat+2*(f 1).toNat+4*(f 2).toNat+
  8*(f 3).toNat+16*(f 4).toNat
def column (x : Row) (s : Int) := sampleColumn (fun t => run x t (s+4))
def vertical (z : Nat) := sampleColumn (fun t => (walk z t).testBit (4-t))
def unfoldFive (w : Nat) := [10,28,4,19,13,27,0,22,8,30,6,17,15,25,2,20,
  11,29,5,18,12,26,1,23,9,31,7,16,14,24,3,21][w]?.getD 0

theorem inverse : ∀ m : Fin 32,unfoldFive (vertical (32+m.val))=packed (32+m.val) := by
  decide +kernel

variable {x : Row} {s : Int} {c : Cfg} {n t z : Nat}

theorem sample_eq (h : Top x s z) : column x s=vertical z := by
  have b (t : Nat) (l : t≤4) : run x t (s+4)=(walk z t).testBit (4-t) := by
    have v := shifted h t (4-t)
    rw [show s+↑t+↑(4-t:Nat)=s+4 by omega] at v
    exact v
  rw [column,vertical,sampleColumn,sampleColumn]
  simp only [b 0 (by decide),b 1 (by decide),b 2 (by decide),b 3 (by decide),b 4 (by decide)]

theorem one_column (h : Top x s z) (l : 32≤z) (u : z<64) :
    unfoldFive (column x s)=read x s := by
  rw [sample_eq h,read_top h]
  have r := inverse ⟨z-32,by omega⟩
  dsimp only at r
  rw [Nat.add_sub_of_le l] at r
  exact r

theorem Rel.peek (h : Rel x s c) : decode (unfoldFive (column x s))=c := by
  rw [←h.readout]
  obtain ⟨i,g,_⟩ := h
  have w : ∀ i : Node,32≤tag i ∧ tag i<64 := by decide +kernel
  rw [one_column g (w i).1 (w i).2]

def marker (x : Row) (t : Nat) := ∀ k<4, run x (t+k) 3=idle k

theorem detect (s : ∀ j<t+4,run x j 3=idle j) : marker x t ↔ t%11=0 := by
  have e : ∀ i : Fin 11,(∀ k : Fin 4,idle (i.val+k.val)=idle k.val) ↔ i.val=0 := by
    decide +kernel
  rw [←e ⟨t%11,by omega⟩]
  have m (k : Nat) (l : k<4) : run x (t+k) 3=idle (t%11+k) := by
    rw [s _ (by omega),idle,idle,show (t+k)%11=(t%11+k)%11 by omega]
  constructor
  · intro h k;rw [←m k k.isLt];exact h k k.isLt
  intro h i l
  rw [m i l]
  exact h ⟨i,l⟩

theorem sync (a b : Bool) (h : before (start a b) n) (l : t≤11*n) :
    marker (board a b) t ↔ t%11=0 := by
  apply detect
  by_cases v : a=true ∨ b=false
  · have u : n≤commands a b := Nat.le_of_not_lt (fun p => h _ p (stopped v).2.1)
    have w : 4≤lag a b := by cases a <;> cases b <;> decide
    have q := (stopped v).2.2
    exact fun j r => (finish v).1 _ (by omega)
  have y : a=false ∧ b=true := by cases a <;> cases b <;> simp_all
  rw [y.1,y.2]
  exact fun _ _ => silent _

/-- Five consecutive ticks, taken at one physical site. The site changes
by eleven only between commands. The stationary column provides the marker. -/
theorem inspect (a b : Bool) (h : before (start a b) n) :
    marker (board a b) (11*n) ∧
    decode (unfoldFive (sampleColumn (fun d => run (board a b) (11*n+d) (48+↑(11*n:Nat)))))=
      iterateSource CTS.next (start a b) n := by
  refine ⟨(sync a b h (Nat.le_refl _)).mpr (by omega),?_⟩
  have m := ((loaded a b).visit h).peek
  rw [column,show (44:Int)+↑(11*n:Nat)+4=48+↑(11*n:Nat) by omega] at m
  simp only [run_add]
  exact m

end Rule30.Quick.Stop.Free.Port.Cadence.Duet
