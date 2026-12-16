import Rule30.QueueVetoSwellCode

/-! A dyadic rank clock, starting at physical tick one. The
moving source parser is defined for every command. No rank,
extent or timestamp enters the stationary alarm. -/
namespace Rule30.QueueVeto.Swell
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

theorem western (a b : Bool) : Base (row a b) (-88) 47 := by
  intro i g
  rw [base _ _ _ (by omega)]
  congr 1
  omega

def driver (a b : Bool) : Clock where
  x := row a b
  d := 39
  P := 1
  E := 0
  H := by
    intro i l
    exact (start a b).returns (P:=1) (k:=33) (by cases a <;> cases b <;> decide) i (by omega)
  B j := (39-inspect (-88) (2^j)).toNat
  L j := by
    have g := interior (-88) (2^j)
    rw [Nat.one_mul,show 39-↑(39-inspect (-88) (2^j)).toNat=inspect (-88) (2^j) by omega]
    exact (western a b).changed _

def rank (a b : Bool) := (driver a b).tap
def scene (a b : Bool) : View := fun t i => (driver a b).row (1+t) (rank a b i)
def stamp (a b : Bool) := Needle.walk (program a b) (scene a b) 1
def due (p : Bool) : Nat := if p then 64 else 32

variable (a b : Bool)

theorem position (t i : Nat) :
    scene a b t i=run (row a b) (1+t) (rank a b i+↑(1+t:Nat)) := by
  change Ruler.frame (row a b) (1*(1+t)) _=_
  rw [Nat.one_mul]
  rfl

theorem taps (i : Fin 4) : rank a b i.val=6+↑(offset i.val) := by
  have u : Ray.walk (data a b >>> offset i.val) (2^i.val)=(data a b >>> offset i.val) ^^^ 1 :=
    (by decide +kernel : ∀a b,∀k : Fin 4,
      Ray.walk (data a b >>> offset k.val) (2^k.val)=(data a b >>> offset k.val) ^^^ 1) a b i
  apply (driver a b).locate ((start a b).higher (offset i.val))
  rw [show (driver a b).P=1 from rfl,Nat.one_mul]
  exact u

theorem toggle (t i : Nat) :
    scene a b (t+2^i) i=(!scene a b t i) := by
  rw [scene,←Nat.add_assoc]
  exact Bool.eq_not_of_ne ((driver a b).front (1+t) i).1

theorem clock (n : Nat) : Counts (scene a b) n := by
  intro i _ t l
  suffices g : scene a b t i=scene a b 0 i from
    ⟨g,(toggle a b t i).trans (congrArg (!·) g)⟩
  obtain ⟨m,rfl⟩ := l
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,show 2^(i+1)=2^i+2^i by rw [Nat.pow_succ,Nat.mul_two],
      ←Nat.add_assoc,toggle,toggle,Bool.not_not]
    rwa [show 2^i+2^i=2^(i+1) by rw [Nat.pow_succ,Nat.mul_two]]

theorem boot (i : Fin 4) : scene a b 0 i.val=mask a b i.val := by
  rw [position,taps]
  exact ((start a b).run 1 (offset i.val)).trans
    ((by decide +kernel : ∀a b,∀i : Fin 4,
      (Ray.walk (data a b) 1).testBit (offset i.val)=mask a b i.val) a b i)

theorem loaded : Loaded (scene a b) [true] := by
  intro i h
  have f : i=0 := by change i<1 at h;omega
  subst i
  exact boot a b 0

theorem appointment (k : Nat) (l : ∀v<k,tape a b v≠[]) :
    stamp a b k=Needle.book (scene a b 0) k (tape a b k) :=
  Needle.dates (loaded a b) (clock a b _) l

theorem heads (k : Nat) (h : tape a b k≠[]) :
    run (row a b) (1+(stamp a b k).date) (rank a b k+↑(1+(stamp a b k).date:Nat))=
      (tape a b k).head?.getD false := by
  rw [←position]
  exact Needle.physical (loaded a b) (clock a b _) h

theorem writes (k : Nat) (h : tape a b k≠[]) :
    Needle.write (program a b) (scene a b) k (stamp a b k)=
      Veil.issue (program a b) k ((tape a b k).head?.getD false) := by
  rw [Needle.write,Needle.head,position]
  exact congrArg (Veil.issue (program a b) k) (heads a b k h)

theorem order (k : Nat) (h : tape a b k≠[]) :
    let gap := Needle.due k (stamp a b (k+1)).extent
    (stamp a b k).date<gap ∧ gap<(stamp a b (k+1)).date :=
  Needle.order (loaded a b) (clock a b _) h

theorem opening (k : Fin 3) : tape a b k.val≠[] ∧ k.val+(tape a b k.val).length≤4 :=
  (by decide +kernel : ∀a b,∀i : Fin 3,tape a b i.val≠[] ∧ i.val+(tape a b i.val).length≤4) a b k

theorem early (k : Fin 3) :
    stamp a b k.val=Needle.book (mask a b) k.val (tape a b k.val) := by
  rw [appointment _ _ _ (Veil.earlier_live _ _ _ (opening a b k).1),Needle.book,Needle.book,
    Needle.pack_eq _ _ (M:=scene a b 0) (N:=mask a b)
      (fun i _ v => boot a b ⟨i,Nat.lt_of_lt_of_le v (opening a b k).2⟩)]

theorem visits :
    stamp a b 1=⟨3,16⟩ ∧ stamp a b 2=⟨if a then 4 else 3,due a⟩ := by
  refine ⟨(early a b 1).trans ?_,(early a b 2).trans ?_⟩ <;>
    cases a <;> cases b <;> decide +kernel

theorem readA : run (row a b) 17 53=a := by
  have z := heads a b 1 (opening a b 1).1
  rw [(visits a b).1,show rank a b 1=36 from taps a b 1,(generation a b).1] at z
  exact z

theorem readB : run (row a b) (1+due a) (35+↑(1+due a:Nat))=b := by
  have z := heads a b 2 (opening a b 2).1
  rw [(visits a b).2,show rank a b 2=35 from taps a b 2,(generation a b).2.1] at z
  exact z

end Rule30.QueueVeto.Swell
