import Rule30.BobbinRelayRailTwinQuartetFork

/-! Propagate a finite choice of end markers after any number
of complete pulses. All alternatives use the same physical word. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def Holds (x : Tape) (n : Nat) (p : Trace) (d : Nat) (s : Marks) :=
  ∃a ∈ s, Primed x n p d a

structure Piece where
  width : Nat
  extra : Nat
  next : Trace
  marks : Marks

def Piece.span (t : Piece) := t.width+2

def Piece.valid (t : Piece) (w r : Nat) (p : Trace) (s : Marks) : Bool :=
  let u := part p r
  let z := Repeat.manyBits u w
  let ext := (past t.next (r+t.extra)).take t.extra
  t.next.length == 15 &&
    walk p w.testBit t.span == t.next &&
    Repeat.manyBits p w % 2^t.span == w % 2^t.span &&
    walk u z.testBit t.span == part t.next r &&
    ext ++ part t.next r == past t.next (r+t.extra) &&
    s.all fun a => check t.width (t.extra+48) z ((u++p).take 4) a
      (t.marks.map fun b => ext.reverse ++ b)

variable {x : Tape} {n d w k : Nat} {p q : Trace} {s b : Marks}

theorem Piece.pass (t : Piece) (e : t.valid w (d%15) p s=true)
    (h : Holds x n p d s) (v : Window x n t.span w.testBit) :
    Holds x (n+t.span) t.next (d+t.extra) t.marks := by
  obtain ⟨a,ha,f⟩ := h
  have pe (q : Trace) : part q (d%15)=part q d := by simp [part]
  simp only [valid,Bool.and_eq_true,beq_iff_eq,pe] at e
  obtain ⟨⟨⟨⟨⟨hq,hs⟩,stable⟩,walked⟩,split⟩,ok⟩ := e
  have z := steady hs stable
  have y := z.window v f.train
  have r := z.advance f.length hq y walked f.train
  obtain ⟨c,hc,g⟩ := checked y f.recent f.mark (List.all_eq_true.mp ok a ha)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  have u := splice hq r split g
  refine ⟨b,hb,hq,?_,u.1,u.2⟩
  rw [v.sweep f.incoming,Primed.walk_take,hs]

abbrev Route := List Piece

def width : Route → Nat
  | [] => 0
  | t::u => t.span + width u

def gain : Route → Nat
  | [] => 0
  | t::u => t.extra + gain u

def valid (q : Trace) (b : Marks) : Route → Nat → Nat → Trace → Marks → Bool
  | [],_,_,p,s => p == q && s == b
  | t::u,w,d,p,s => t.valid (w % 2^t.span) (d%15) p s &&
    valid q b u (w >>> t.span) (d+t.extra) t.next t.marks

variable {u v : Route} {r : Trace} {a : Marks}

theorem join (h : valid q b u w d p s=true)
    (e : valid r a v (w >>> width u) (d+gain u) q b=true) :
    valid r a (u++v) w d p s=true := by
  induction u generalizing w d p s with
  | nil =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1,h.2]
    exact e
  | cons t u ih =>
    rw [valid,Bool.and_eq_true] at h
    rw [width,gain,Nat.shiftRight_add,←Nat.add_assoc] at e
    rw [List.cons_append,valid,Bool.and_eq_true]
    exact ⟨h.1,ih h.2 e⟩

theorem advance (e : valid q b u w d p s=true)
    (h : Holds x n p (15*k+d) s) (v : Window x n (width u) w.testBit) :
    Holds x (n+width u) q (15*k+d+gain u) b := by
  induction u generalizing w d p s n with
  | nil =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at e
    rw [←e.1,←e.2]
    exact h
  | cons t u ih =>
    rw [width] at v
    rw [valid,Bool.and_eq_true] at e
    have l : Window x n t.span (w % 2^t.span).testBit := by
      intro i hi
      simp [v i (by omega),Nat.testBit_mod_two_pow,hi]
    have y := t.pass (by rw [show (15*k+d)%15=d%15 by omega];exact e.1) h l
    rw [width,gain,←Nat.add_assoc,←Nat.add_assoc (15*k+d),
      Nat.add_assoc (15*k) d t.extra]
    apply ih e.2 (by rw [←Nat.add_assoc];exact y)
    intro i hi
    rw [Nat.add_assoc,v _ (by omega),Nat.testBit_shiftRight]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
