import Rule30.TagRelayApexBeaconStream
import Rule30.HiddenTileHollyApexFlag

/-! A single unclocked detector for any sequence of compiled Bridge
tables. The longer command leaves a larger interval outside the protected
prefix. Every offset in that interval is screened by a high sample
that would fall in the next launch's blank strip. -/
namespace Rule30.TagRelay.Apex.Repeater
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fixed (tone baseline)
open Rotor.Front.Pair.Compass (bit)

def length := 541678
def last := 394912

def probe (j : Fin 486) := 88+303*j.val
def detected (x : Row) (t : Nat) :=
  Fixed.alarm x t=true ∧ ∀j : Fin 486,run x (t+probe j) sensor=true

variable {x : Row} {i : Nibble} {t : Nat}

theorem high (j : Fin 486) : tone 5 (2109+probe j)=true := by
  have a : bit (-164+10*↑(2109+88-662:Nat))=true := by decide +kernel
  rw [tone,if_neg (by unfold probe;omega),baseline,if_neg (by unfold probe;omega)]
  exact (bit.same (by unfold probe;omega)).trans a

theorem cover (d : Nat) (l : 1≤d) (h : d≤146771) :
    ∃j : Fin 486,d+22≤probe j ∧ probe j≤d+422 := by
  exact ⟨⟨(d+236)/303,by omega⟩,by unfold probe;dsimp;omega,by unfold probe;dsimp;omega⟩

def Good (x : Row) (i : Nibble) := ∀t,t≤last → run x t sensor=tone i t

theorem Good.blank (g : Good x i) : Beacon.Blank x := by
  intro j l u
  have z : ∀k : Fin 423,22≤k.val → Fixed.startup.testBit k.val=false := by decide +kernel
  rw [g _ (by unfold last;omega),tone,if_neg (by omega),baseline,if_pos (by omega)]
  exact z ⟨j,by omega⟩ l

theorem Good.prefix (g : Good x i) (h : t+6≤last) :
    Fixed.alarm x t=Fixed.signature (tone i) t := by
  unfold Fixed.alarm Fixed.signature
  dsimp
  rw [g t (by omega),g (t+1) (by omega),g (t+2) (by omega),g (t+3) (by omega),
    g (t+4) (by omega),g (t+5) (by omega),g (t+6) h]

theorem Good.exact (g : Good x i) (b : Beacon.Blank (run x length)) (l : t<length) :
    detected x t ↔ i=5 ∧ t=2109 := by
  constructor
  · intro h
    by_cases v : t+6≤last
    · exact (Fixed.unique _ _).mp ((g.prefix v).symm.trans h.1)
    obtain ⟨j,a,c⟩ := cover (length-t) (by omega) (by unfold length last at *;omega)
    have z := h.2 j
    rw [show t+probe j=length+(t+probe j-length) by omega,run_add,
      b _ (by omega) (by omega)] at z
    contradiction
  rintro ⟨rfl,rfl⟩
  refine ⟨(g.prefix (by decide)).trans ((Fixed.unique _ _).mpr ⟨rfl,rfl⟩),?_⟩
  intro j
  exact (g _ (by unfold last probe;omega)).trans (high j)

theorem shift (x : Row) (s t : Nat) : detected x (s+t) ↔ detected (run x s) t := by
  unfold detected Fixed.alarm Fixed.signature
  simp only [←run_add,Nat.add_assoc]

end Rule30.TagRelay.Apex.Repeater
