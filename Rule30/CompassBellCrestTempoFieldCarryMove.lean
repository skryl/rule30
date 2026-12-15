import Rule30.CompassBellCrestTempoFieldCarryRead

/-! Replay the controlled strip through 71 Field gates. One
change at each raw tap may be made on a diagnostic copy. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
open Rule30.HiddenTile (Strip)
open Rule30.HiddenTile.Pine (Below)
open Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Exit (paint Fitted)
open Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap (change)
open Rule30.HiddenTile.Difference.Pivot.Five.Stock (flip)

def wire (z : Int) (y : Row) : Nat → Row
  | 0 => y
  | k+1 => paint (z+↑(k+1:Nat)) (wire z y k)

def BaseAt (x : Row) (z : Int) (y : Row) (k : Nat) :=
  Below x (z+↑k) (wire z y k)
def Stage (x : Row) (z : Int) (y : Row) (k v : Nat) :=
  BaseAt x z y k ∧ Strip x (z+↑k) (Duo.width k) v

variable {x y : Row} {z j : Int} {k v t : Nat} {a b e f : Bool} {g : Op}

theorem BaseAt.fitted (s : BaseAt x z y (k+1)) :
    Fitted x (z+↑(k+1:Nat)) (wire z y k) := by
  intro i hi
  rw [s i hi,wire]

theorem BaseAt.next (s : BaseAt x z y (k+1)) :
    BaseAt (run x 8) z y k := by
  have h := s.fitted.next
  rwa [show z+↑(k+1:Nat)-1=z+↑k by omega] at h

theorem Stage.packet (s : Stage x z y (k+1) v) :
    Strip x (z+↑(k+1:Nat)-9) (9+Duo.width (k+1)) (Duo.body v) :=
  Rule30.HiddenTile.Pace.join (l:=9) s.1.fitted.last s.2 (by decide)

theorem Stage.next (s : Stage x z y (k+1) v) :
    Stage (run x 8) z y k (Duo.advance v) := by
  have h := Duo.rolled s.packet 8
  rw [show z+↑(k+1:Nat)-9+↑(8:Nat)=z+↑k by omega,
    show 9+Duo.width (k+1)-2*8=Duo.width k by unfold Duo.width;omega] at h
  exact ⟨s.1.next,h⟩

theorem Stage.after (d : Nat) (s : Stage x z y (d+k) v) :
    Stage (run x (8*d)) z y k (Duo.series d v) := by
  induction d generalizing x v with
  | zero =>
    rw [Nat.zero_add] at s
    exact s
  | succ d ih =>
    rw [show d+1+k=d+k+1 by omega] at s
    rw [show 8*(d+1)=8+8*d by omega,run_add,Duo.series]
    exact ih s.next

theorem altered {i : Nat} (h : Strip x j k v) (e : Bool) :
    Strip (Duo.mark x (j+↑i) e) j k (toggle v i e) := by
  cases e
  · exact h
  exact change h i

def first (x : Row) (z : Int) (e : Bool) := Duo.mark x (z+119) e
def next (x : Row) (z : Int) (a e f : Bool) :=
  Duo.mark (run (first x z e) (delay a)) (z+115+↑(delay a)) f

theorem Stage.first (s : Stage x z y 71 (strip g a b)) (e : Bool) :
    Stage (Carry.first x z e) z y 71 (toggle (strip g a b) 48 e) := by
  constructor
  · intro i hi
    cases e
    · exact s.1 i hi
    rw [Carry.first,Duo.mark,if_pos rfl,
      Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,if_neg (by omega),s.1 i hi]
  rw [Carry.first,show z+119=z+↑(71:Nat)+↑(48:Nat) by omega]
  exact altered s.2 _

theorem Stage.front (s : Stage x z y 71 (strip g a b)) (e : Bool) :
    Strip (run (Carry.first x z e) (delay a)) (z+62+↑(delay a))
      (508-2*delay a) (Carry.front g a b e) := by
  have h := Duo.rolled (s.first e).packet (delay a)
  rw [show z+↑(70+1:Nat)-9=z+62 by omega] at h
  exact h

theorem Stage.raw (s : Stage x z y 71 (strip g a b)) (e : Bool) :
    run (Carry.first x z e) (delay a) (z+115+↑(delay a))=b := by
  have d : delay a≤3 := by cases a <;> decide
  rw [show z+115+↑(delay a)=z+62+↑(delay a)+↑(53:Nat) by omega]
  exact (s.front e 53 (by omega)).trans (verified g a b e false).1

theorem Stage.start (s : Stage x z y 71 (strip g a b)) (e f : Bool) :
    Stage (run (Carry.next x z a e f) (8-delay a)) z y 70 (merge g a b e f) := by
  have d : delay a≤3 := by cases a <;> decide
  constructor
  · intro i hi
    rw [←(s.first e).1.next i hi,show 8=delay a+(8-delay a) by omega,
      Nat.add_sub_cancel_left,run_add]
    cases f
    · rfl
    apply light_cone
    intro w _ l
    rw [Carry.next,Duo.mark,if_pos rfl,Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,
      if_neg (by omega)]
  have h := Duo.rolled (altered (i:=53) (s.front e) f) (8-delay a)
  rw [show z+62+↑(delay a)+↑(53:Nat)=z+115+↑(delay a) by omega,
      show z+62+↑(delay a)+↑(8-delay a)=z+↑(70:Nat) by omega,
      show 508-2*delay a-2*(8-delay a)=Duo.width 70 by unfold Duo.width;omega] at h
  exact h

theorem Stage.finish (s : Stage x z y 71 (strip g a b)) (e f : Bool) :
    let u := run (Carry.next x z a e f) (568-delay a)
    Below u z y ∧ u z=false ∧ u (z+1)=test g (a ^^ e) (b ^^ f) := by
  have h := Stage.after (k:=0) 70 (s.start e f)
  have d : delay a≤3 := by cases a <;> decide
  rw [←run_add,show 8-delay a+8*70=568-delay a by omega] at h
  obtain ⟨_,l,m⟩ := verified g a b e f
  obtain ⟨v,w⟩ := h
  rw [BaseAt,Int.natCast_zero,Int.add_zero,wire] at v
  rw [Int.natCast_zero,Int.add_zero] at w
  have r := w 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at r
  exact ⟨v,r.trans l,(w 1 (by decide)).trans m⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
