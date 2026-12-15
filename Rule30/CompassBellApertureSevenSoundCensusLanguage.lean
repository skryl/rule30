import Rule30.CompassBellApertureSevenSoundCensusGhost
import Rule30.CompassBellCrestGridSeparate

/-! Even on the subfamily with the same selector, matching
parity, high contact and valid empty parse, no finite automaton
can distinguish real exhaustions from decoys. The automaton may
scan both redundant copies of the source data. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census.Language
open Rotor.Front.Pair.Compass.Ring.Peak.Color (Count regular)
open Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid (tableCount)
open SparseTag (Bits)

variable {S : Type} (op : S → Bool → S)
abbrev Memory (S : Type) := Bool × (S → S) × (S → S) × S
def update (a : Memory S) (b : Bool) : Memory S :=
  (a.1 ^^ b,
   fun x => (request b).foldl op (a.2.1 x),
   fun x => (slot b).foldl op (a.2.2.1 x),
   op a.2.2.2 b)

theorem digest (v : Bits) (a : Memory S) :
    v.foldl (update op) a=
    (a.1 ^^ parity v,
     fun x => (requests v).foldl op (a.2.1 x),
     fun x => (slots v).foldl op (a.2.2.1 x),
     v.foldl op a.2.2.2) := by
  induction v generalizing a with
  | nil => simp [parity,requests,slots]
  | cons b v ih =>
    rw [List.foldl_cons,ih]
    simp only [update,parity,Bool.xor_assoc,slots,requests,List.flatMap_cons,List.foldl_append,
      List.foldl_cons]

def initial (x : S) : Memory S := (false,id,id,op x false)

theorem read (v : Bits) (x : S) :
    v.foldl (update op) (initial op x)=
    (parity v,
     fun y => (requests v).foldl op y,
     fun y => (slots v).foldl op y,
     (false::v).foldl op x) := by
  simp only [digest,initial,Bool.false_xor,id_eq,List.foldl_cons]

theorem duplicate {u v : Bits} (x : S)
    (e : u.foldl (update op) (initial op x)=v.foldl (update op) (initial op x)) :
    parity u=parity v ∧
      (false::u).foldl op x=(false::v).foldl op x ∧
      (raw u false).foldl op x=(raw v false).foldl op x := by
  rw [read,read] at e
  simp only [Prod.mk.injEq] at e
  obtain ⟨p,z,a,d⟩ := e
  refine ⟨p,d,?_⟩
  have f (y : S) : (requests u).foldl op y=(requests v).foldl op y := congrFun z y
  have g (y : S) : (slots u).foldl op y=(slots v).foldl op y := congrFun a y
  simp only [raw,side,prelude,data,requests,slots,List.flatMap_append,List.flatMap_cons,
    List.foldl_append,p]
  unfold requests at f
  unfold slots at g
  rw [f,g]

def Matching (v : Bits) := parity v=false

theorem collision (c : Count S) (x : S) (d : Nat) :
    ∃u v : Bits,u.length=v.length ∧ d≤u.length ∧
      Matching u ∧ Matching v ∧
      Power (number u false) ∧ ¬Power (number v false) ∧
      (false::u).foldl op x=(false::v).foldl op x ∧
      (raw u false).foldl op x=(raw v false).foldl op x := by
  obtain ⟨t⟩ := tableCount c x
  let s := Count.bit.pair (t.pair (t.pair c))
  let j := d+s.size*s.size+s.size+2
  have l : s.size*s.size+s.size+2<2^j :=
    Nat.lt_of_le_of_lt (by unfold j;omega) Nat.lt_two_pow_self
  obtain ⟨u,v,q,m,_,a,b,e⟩ := Population.Language.collision s (update op) (initial op x) j l
  obtain ⟨p,r,y⟩ := duplicate op x e
  have eq (z : Bits) : number z false=Population.number z := by
    simp [number,data,Transfer.ones,Population.number]
  rw [←eq] at a b
  have h := evenCount u false a
  have k := (Population.brackets u).1
  rw [m] at k
  have g := (Population.range u).2
  refine ⟨u,v,q,?_,h.symm,p.symm.trans h.symm,a,b,r,y⟩
  unfold j at l;unfold j at k
  have := Nat.lt_two_pow_self (n:=j)
  unfold j at this
  omega

theorem rawHard {L : Bits → Prop} (d : Nat)
    (h : ∀v : Bits,d≤v.length → Matching v →
      (L (raw v false) ↔ Two.alarm.eventually (code.row (false::v)))) :
    ¬regular L := by
  rintro ⟨T,⟨c⟩,x,f,b,g⟩
  obtain ⟨u,v,z,l,i,j,p,q,_,a⟩ := collision f c x d
  have e := (g _).mpr ((h u l i).mpr ((verdict u false).1.mpr p))
  rw [a] at e
  exact q ((verdict v false).1.mp ((h v (by omega) j).mp ((g _).mp e)))

theorem hard {L : Bits → Prop} (d : Nat)
    (h : ∀v : Bits,d≤v.length → Matching v →
      (L (false::v) ↔ alarmBit.eventually (code.row (false::v)))) :
    ¬regular L := by
  rintro ⟨T,⟨c⟩,x,f,b,g⟩
  obtain ⟨u,v,z,l,i,j,p,q,a,_⟩ := collision f c x d
  have e := (g _).mpr ((h u l i).mpr ((verdict u false).2.mpr p))
  rw [a] at e
  exact q ((verdict v false).2.mp ((h v (by omega) j).mp ((g _).mp e)))

end Rule30.Watched.Control.Seven.Edge.Sound.Census.Language
