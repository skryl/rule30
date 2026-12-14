import Rule30.CompassDuplexEngine
import Rule30.CompassDuplexGate

/-!
The stationary controller on the left and moving port on the right
share one initial row. The two direction inputs differ at site 7
alone. Their second raw digits differ at every odd return.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duplex
open Ruler

def seed (b e : Bool) : Row := fun j =>
  if 8<j then rail 0 j else if j≤0 then Clock.wall 0 (-j).toNat
  else if j=8 then true else if j=7 then b else if j=4 then e else false

theorem seed.armed (b e : Bool) : Armed (seed b e) :=
  ⟨fun _ h => if_pos h,rfl⟩

theorem seed.starts (b e : Bool) : Clock.Starts (seed b e) := by
  refine ⟨?_,rfl,fun _ => rfl⟩
  intro i
  rw [seed,if_neg (by omega),if_pos (by omega),show (- -↑i:Int).toNat=i by omega]

theorem seed.raw (b e : Bool) : Duplex.raw (seed b e)=⟨true,b,false,false,e,false⟩ := rfl

def alarm : Detector :=
  ⟨-7,[true,true,false,true,false,true,false,true,false,false,false],by decide⟩

theorem alarm.iff (x : Row) :
    alarm.fires x ↔ ∀ i : Nat, i<11 → x (-7+i)=(171:Nat).testBit i := by
  have p : ∀ i : Fin alarm.pattern.length, alarm.pattern.get i=(171:Nat).testBit i.val :=
    by decide +kernel
  constructor
  · intro h i hi
    exact (h ⟨i,hi⟩).trans (p ⟨i,hi⟩)
  intro h i
  exact (h _ i.isLt).trans (p i).symm

theorem alarm.now (b e : Bool) : alarm.fires (seed b e) :=
  (alarm.iff _).mpr fun i hi =>
    (show ∀ b e : Bool, ∀ k : Fin 11, seed b e (-7+k.val)=(171:Nat).testBit k.val
      by decide +kernel) b e ⟨i,hi⟩

private theorem stamp {x : Row} (g : Clock.Starts x) {t : Nat}
    (h : alarm.fires (run x t)) : t%18=0 := by
  have check : ∀ p : Fin 18,
      (∀ i : Fin 8, Clock.wall p.val (7-i.val)=(171:Nat).testBit i.val) →
      p.val=0 ∨ p.val=10 := by decide +kernel
  have a : t%18=0 ∨ t%18=10 := by
    apply check ⟨_,by omega⟩
    intro i
    have q := (alarm.iff _).mp h i.val (by omega)
    rw [show (-7:Int)+i.val= -↑(7-i.val:Nat) by omega,g.fixed,
      Clock.phase (t:=t) (u:=t%18) (by omega)] at q
    exact q
  rcases a with e|e
  · exact e
  apply False.elim
  apply (g.stable (t/18)).ten
  intro i
  have q := (alarm.iff _).mp h (8+i.val) (by omega)
  rw [show (-7:Int)+↑(8+i.val:Nat)=1+i.val by omega] at q
  rw [← run_add,show 18*(t/18)+10=t by omega,q]
  exact (show ∀ k : Fin 3, (171:Nat).testBit (8+k.val)=false by decide) i

theorem alarm.future {x : Row} (g : Clock.Starts x) {t : Nat} (p : 0<t) :
    ¬alarm.fires (run x t) := by
  intro h
  have a := stamp g h
  have u := (g.stable (t/18-1)).pass.2
  have q := (alarm.iff _).mp h 8 (by decide)
  rw [← run_add,show 18*(t/18-1)+18=t by omega] at u
  exact Bool.noConfusion (u.symm.trans q)

theorem alarm.event (b e : Bool) (t : Nat) :
    alarm.fires (run (seed b e) t) ↔ t=0 := by
  constructor
  · intro h
    exact Nat.eq_zero_of_not_pos (fun p => alarm.future (seed.starts b e) p h)
  rintro rfl
  exact alarm.now _ _

/-- The third digit is stored with a polarity determined by the
lower two digits and the two persistent control bits. -/
def Port.polarity (s : Port) :=
  if s.b then (s.c ^^ s.e) && s.d
  else if s.e then s.c || s.d else (!s.c) && s.d

def Port.value (s : Port) := s.low+4*(s.f ^^ s.polarity).toNat

theorem Port.digit (s : Port) :
    s.advance.value=(s.value + if s.b then 1 else 7)%8 := by
  obtain ⟨a,b,c,d,e,f⟩ := s
  have r : ∀ a b c d e f : Bool, let v : Port := ⟨a,b,c,d,e,f⟩
      v.advance.value=(v.value+if b then 1 else 7)%8 := by decide +kernel
  exact r a b c d e f

def turn (x : Row) : Row := fun j => if j=7 then !x j else x j

theorem seed.turn (b e : Bool) : Duplex.turn (seed b e)=seed (!b) e := by
  funext j
  by_cases h : j=7
  · subst j;rfl
  simp [Duplex.turn,seed,h]

theorem Armed.turn {x : Row} (h : Armed x) : Armed (Duplex.turn x) :=
  ⟨fun j g => by rw [Duplex.turn,if_neg (by omega),h.east j g],h.enable⟩

def visit (x : Row) (n : Nat) := raw (frame x (310*n))

theorem Armed.visit_next {x : Row} (h : Armed x) (n : Nat) :
    visit x (n+1)=(visit x n).advance := by
  rw [visit,visit,Nat.mul_succ,add,(h.always n).round]

theorem Armed.compare {x : Row} (h : Armed x) (n : Nat) :
    let s := visit x n
    let u := visit (Duplex.turn x) n
    s.b=(raw x).b ∧ u.b=(!s.b) ∧ u.c=s.c ∧ u.e=s.e ∧
      u.d=(s.d ^^ decide (n%2=1)) := by
  induction n with
  | zero =>
    dsimp only [visit]
    rw [Nat.mul_zero,origin,origin]
    simp [raw,Duplex.turn]
  | succ n ih =>
    obtain ⟨b,c,d,e,f⟩ := ih
    dsimp only
    rw [h.visit_next,h.turn.visit_next]
    simp only [Port.advance,Port.carry,c,d,e,f]
    refine ⟨b,trivial,trivial,trivial,?_⟩
    rw [show decide ((n+1)%2=1)=(!decide (n%2=1)) by
      by_cases p : n%2=1
      · rw [decide_eq_true p,decide_eq_false (by omega)];rfl
      rw [decide_eq_false p,decide_eq_true (by omega)];rfl]
    exact (show ∀ b c d p : Bool, ((d ^^ p) ^^ ((!b)==c))=
      ((d ^^ (b==c)) ^^ (!p)) by decide) _ _ _ _

end Rule30.Rotor.Front.Pair.Compass.Duplex
