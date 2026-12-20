import Rule30.BobbinRelayPageSignal

/-!
One program holds both pages. The physical AND on site 2562 at
tick 13 selects the continuation. Two explicit periodic exteriors
work for all page pairs. No runtime edits are used in the ordinary
trajectory. A separate one-site override selects the other page.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Pages
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view)
open Rotor.Front.Pair.Compass (bit)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

def lead (s : Program) := view (Ring.setup false (Station.back false (Serial.tape (tables s)))) (-2550)
def board (s : Program) (p q : Bool) := Gate.load (lead s) p q
def probe (s : Program) (p q r : Bool) := Gate.clamp (board s p q) r
def raw (s : Program) (p q : Bool) : Word :=
  p::q::s.a.1::s.a.2::s.b.1::s.b.2::s.data.flatMap (fun d => [d.1,d.2])
def pairs : Word → List Cell
  | a::b::v => (a,b)::pairs v
  | _ => []
def parse : Word → Program
  | _::_::a::b::c::d::v => ⟨(a,b),(c,d),pairs v⟩
  | _ => ⟨(false,false),(false,false),[]⟩
def input (v : Word) := board (parse v) (letter v 0) (letter v 1)
def duration (v : Word) := 5525+anchor (tables (parse v)).length
def encoding := Finite.patch duration input

variable {s : Program} {x : Row} {p q r : Bool} {n m t k : Nat}

theorem wired (s : Program) : Gate.Wired (lead s) false (Serial.tape (tables s)) := by
  intro j _
  rw [lead,view,view,show (-2550:Int)+(2550+j)=j by omega]

theorem entered (s : Program) (p q : Bool) :
    Serial.Loaded (run (board s p q) 5525) (tables s) (code (p && q)) := by
  have h := Gate.restored (wired s) p q
  rw [Bool.false_xor] at h
  exact h

theorem selected (s : Program) (p q r : Bool) :
    Serial.Loaded (run (probe s p q r) 5512) (tables s) (code r) := by
  have h := Gate.resume (wired s) p q r
  rw [Bool.false_xor] at h
  exact h

theorem pin (s : Program) (p q : Bool) :
    run (board s p q) 13 2562=(p && q) := Gate.contact (wired s) p q

theorem direct (s : Program) (p q : Bool) :
    probe s p q (p && q)=run (board s p q) 13 := Gate.actual (wired s) p q

theorem oneSite (s : Program) (p q : Bool) (j : Int) :
    probe s p q (!(p && q)) j≠run (board s p q) 13 j ↔ j=2562 := by
  rw [←direct]
  simp only [probe,Gate.clamp,Hub.replace]
  split <;> cases p <;> cases q <;> simp_all

theorem exterior (s : Program) (p q : Bool) (k : Nat) :
    board s p q (Serial.left (5525+anchor (tables s).length)-1-↑k)=bit (-↑k) := by
  apply Serial.outside
  intro j l
  rw [run_add]
  exact (entered s p q).final j l

theorem parsed (s : Program) (p q : Bool) : parse (raw s p q)=s := by
  have z (ds : List Cell) : pairs (ds.flatMap (fun d => [d.1,d.2]))=ds := by
    induction ds with
    | nil => rfl
    | cons d ds ih => rw [List.flatMap_cons,List.cons_append,List.cons_append,List.nil_append,pairs,ih]
  rw [raw,parse,z]

theorem prepared (s : Program) (p q : Bool) : encoding.row (raw s p q)=board s p q := by
  have a : input (raw s p q)=board s p q := by rw [input,parsed];rfl
  have e : duration (raw s p q)=5525+anchor (tables s).length := by rw [duration,parsed]
  have h (k : Nat) : input (raw s p q) (Serial.left (duration (raw s p q))-1-↑k)=bit (-↑k) := by
    rw [e,a];exact exterior _ _ _ _
  have b (j : Int) (l : 2580≤j) : input (raw s p q) j=false := by
    rw [a];exact Finite.clear _ _ _ _ l
  exact (Finite.patched duration input (raw s p q) h b).trans a

theorem bound (s : Program) (p q : Bool) :
    (encoding.data (raw s p q)).length≤2906851+2837110*s.data.length := by
  rw [encoding,Finite.patch,Serial.plate,List.length_ofFn,duration,parsed,length]
  unfold Serial.left anchor period
  omega

theorem separate (s : Program) (p q a b : Bool) (j : Int) :
    encoding.row (raw s p q) j≠encoding.row (raw s a b) j ↔
      (j=2568 ∧ p≠a) ∨ (j=2570 ∧ q≠b) := by
  rw [prepared,prepared]
  exact Gate.orthogonal (lead s) p q a b j

private theorem early (g : Serial.Loaded (run x n) (tables s) (code r)) (l : n≤5525) (a : t<n) :
    ¬found x t := by
  intro h
  let d := n+965-t
  have e : t+d=n+965 := by unfold d;omega
  apply conflict (label (code r)) (d:=d) (by unfold d;omega)
  · intro j
    rw [←h _ (by unfold d;omega),←Nat.add_assoc,e,Nat.add_assoc,run_add,g.beat _ (.inl (by omega))]
  intro _
  rw [←h _ (by unfold d;omega),show t+(d-63)=n+902 by unfold d;omega,run_add]
  exact g.blank

theorem observed (g : Serial.Loaded (run x n) (tables s) (code r)) (l : m+n=5525) (t : Nat) :
    (found x t ↔ Report s r (m+t)) ∧
    (detector.fires (run x t) ↔ Report s r (m+t)) := by
  by_cases a : t<n
  · have u := early g (by omega) a
    have v : ¬Report s r (m+t) := by rintro ⟨i,_,e,_⟩;omega
    exact ⟨iff_of_false u v,iff_of_false (fun z => u (confirmed z)) v⟩
  have h := g.vertical (t-n)
  have f := g.spatial (t-n)
  rw [show found (run x n) (t-n) ↔ found x t by
    simp only [found,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (show n≤t by omega)]] at h
  rw [←run_add,Nat.add_sub_of_le (by omega)] at f
  rw [h,f,and_self]
  exact exists_congr fun k => and_congr_right fun _ => and_congr_left fun _ => by omega

theorem allTicks (s : Program) (p q : Bool) (t : Nat) :
    (found (board s p q) t ↔ Report s (p && q) t) ∧
    (detector.fires (run (board s p q) t) ↔ Report s (p && q) t) := by
  have h := observed (entered s p q) (m:=0) rfl t
  rw [Nat.zero_add] at h
  exact h

theorem diagnostic (s : Program) (p q r : Bool) (t : Nat) :
    (found (probe s p q r) t ↔ Report s r (13+t)) ∧
    (detector.fires (run (probe s p q r) t) ↔ Report s r (13+t)) :=
  observed (selected s p q r) rfl t

theorem chooses (s : Program) (p q r : Bool) :
    detector.eventually (probe s p q r) ↔ answer s r=true := by
  rw [←fires]
  constructor
  · rintro ⟨t,z⟩
    exact ⟨_,(diagnostic s p q r t).2.mp z⟩
  rintro ⟨t,z⟩
  have u : 13≤t := by obtain ⟨_,_,v,_⟩ := z;omega
  exact ⟨t-13,(diagnostic s p q r _).2.mpr (by rw [Nat.add_sub_of_le u];exact z)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Pages
