import Rule30.PentaTollEastStrikeGridFifoCadenceDropScan

/-! Compile through one more copy of the fixed interpreter. Its
first counter is the only variable. Its ordinary literal tape length
is strictly increasing in that counter. Thus the physical placement,
chosen solely from the length, also determines the initial counter. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track.Latch.Fixed (cells)
open Probe (fixedBoard)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1600

theorem grow {n : Nat} (p : Fin n → Two.Instr (Fin n)) (i : Fin n)
    {u v : Nat} (l : u<v) :
    Weave.Counter.level (Universal.initial p ⟨i,u,0⟩)<Weave.Counter.level (Universal.initial p ⟨i,v,0⟩) := by
  rw [Entry.height,Entry.height]
  apply Nat.add_lt_add_right
  let a : Two.Config (Fin n) := ⟨i,u,0⟩
  let b : Two.Config (Fin n) := ⟨i,v,0⟩
  have e : Entry.data p a*2≤Entry.data p b := by
    dsimp only [Entry.data,a,b]
    rw [Nat.pow_zero,Nat.mul_one,Nat.mul_one,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have := Nat.pow_le_pow_right (by decide : 0<11) (show u+1≤v from l)
    rw [Nat.pow_succ] at this
    omega
  change (Entry.data p a).log2+1≤(Entry.data p b).log2
  rw [Nat.le_log2 (by have := Entry.odd p b;omega),Nat.pow_succ]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.log2_self_le
    (show Entry.data p a≠0 by have := Entry.odd p a;omega))) e

theorem length {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    (Track.Latch.Fixed.word p s).length=(2^(Weave.Counter.level (Universal.initial p s)+1)+2)*3518437343100928+4194304 := by
  have z : (cells p s).length=2^(Weave.Counter.level (Universal.initial p s)+1) := by
    rw [cells,Weave.Counter.Small.input,List.length_map,Weave.Counter.compact,Weave.Counter.length]
    rfl
  rw [Track.Latch.Fixed.word,TrackLyric.Half.full _ _ _ (Startup.localStart p s),z,
    Startup.exactStride,TrackLyric.Sender.magnitude]

theorem increasing {n : Nat} (p : Fin n → Two.Instr (Fin n)) (i : Fin n)
    {u v : Nat} (l : u<v) :
    Glide.span (Glide.contents p ⟨i,u,0⟩)<Glide.span (Glide.contents p ⟨i,v,0⟩) := by
  have a := (TrackUniform.size (Track.Latch.Fixed.word p ⟨i,u,0⟩)).2.1
  have b := (TrackUniform.size (Track.Latch.Fixed.word p ⟨i,v,0⟩)).1
  rw [length] at a b
  have less {c d : Nat} (h : c<d) : 2^c<2^d := by
    have z := Nat.pow_le_pow_right (by decide : 0<2) (show c+1≤d from h)
    rw [Nat.pow_succ] at z
    have := Nat.two_pow_pos c
    omega
  have e := less (Nat.add_lt_add_right (grow p i l) 1)
  simp only [Glide.span,Glide.contents,literal,List.length_append]
  omega

def reg (u : Nat) : Two.Config (Fin Universal.size) := ⟨Universal.entry,u,0⟩
def original (u : Nat) := fixedBoard Universal.program (reg u)
def width (u : Nat) := Glide.span (Glide.contents Universal.program (reg u))
def atBlock (r u : Nat) := r*width u
def installAt (r u : Nat) := Glide.startRow Universal.program (reg u) (8*r-1)

theorem injective (r : Nat) (a : 0<r) {u v : Nat} (e : atBlock r u=atBlock r v) : u=v := by
  have b : width u=width v := Nat.eq_of_mul_eq_mul_left a e
  rcases Nat.lt_trichotomy u v with h|h|h
  · exact False.elim (Nat.ne_of_lt (increasing Universal.program Universal.entry h) b)
  · exact h
  exact False.elim (Nat.ne_of_lt (increasing Universal.program Universal.entry h) b.symm)

theorem stride (r u : Nat) (a : 0<r) :
    Glide.gap Universal.program (reg u) (8*r-1)+width u=8*atBlock r u := by
  change (8*r-1)*width u+width u=8*(r*width u)
  rw [←Nat.succ_mul,show (8*r-1).succ=8*r by omega,Nat.mul_assoc]

theorem placed (r u : Nat) (a : 0<r) :
    installAt r u=Glide.translated (original u).x (8*atBlock r u) := by
  rw [installAt,Glide.layout _ _ _ (by omega),Glide.displacement,Glide.width _ _ _ (by omega)]
  rw [←stride r u a]
  rfl

theorem station (r u : Nat) (a : 0<r) : Placed (installAt r u) (atBlock r u) := by
  refine ⟨⟨_,Bare.installed Universal.program (reg u),placed r u a⟩,?_⟩
  have b := Glide.placed Universal.program (reg u) (8*r-1) (by omega)
  have g : width u≤atBlock r u := Nat.le_mul_of_pos_left _ a
  have z := stride r u a
  intro i l
  exact b.blank i (by omega)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
