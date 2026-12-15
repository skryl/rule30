import Rule30.QuickIslandsGroveSimulation
import Rule30.QuickIslandsPersistence

/-! On the actual evolving row, every letter has its own toggle
and inspection opportunities. At the first one, sites 7 and 9
hold the parity of all earlier shifted writes. -/
namespace Rule30.Quick.Islands.Grove

def send (d : Nat) (w : Data) (i : Nat) := Tag.secondSlot (coded d w) (4*i)
def write (D : Layout) (d : Nat) (w : Data) (i : Nat) := D.seat (send d w i)
def test (D : Layout) (d : Nat) (w : Data) (i : Nat) := D.seat (trial d w i)

theorem ops {w : Data} {i : Nat} (d : Nat) (a : i<w.length) :
    Tag.load (coded d w) (send d w i)=toggle (decide (cell w i=.toggle)) ∧
    Tag.load (coded d w) (trial d w i)=inspect (decide (cell w i=.test)) := by
  obtain ⟨h,e,_⟩ := preserve d w i a
  have p := bits _ _ h
  rw [e] at p
  have s := size d w
  rw [send,trial,Tag.two (by omega),Tag.two (by omega),Tag.pass2,Tag.pass2,
    if_pos (by omega),if_neg (by omega),if_pos (by omega),if_pos (by omega)]
  exact ⟨congrArg toggle p.1,congrArg inspect p.2.1⟩

theorem seat_data (D : Layout) (u : Tape) (i : Nat) :
    D.plan u (D.seat i)=Tag.load u i ∧
    reg (D.plan u) false (D.seat i)=reg (Tag.load u) false i := by
  cases D
  · exact ⟨rfl,rfl⟩
  exact ⟨live _ _,stretch _ _ _⟩

theorem lines (D : Layout) (d : Nat) {w : Data} {i : Nat} (a : i<w.length) :
    D.plan (coded d w) (write D d w i)=toggle (decide (cell w i=.toggle)) ∧
    D.plan (coded d w) (test D d w i)=inspect (decide (cell w i=.test)) := by
  rw [write,test,(seat_data _ _ _).1,(seat_data _ _ _).1]
  exact ops d a

theorem inputs (D : Layout) (d : Nat) {w : Data} {i : Nat} (a : i<w.length) :
    let x := D.install (coded d w)
    run x (240*write D d w i+11) 0=(!(decide (cell w i=.toggle))) ∧
    run x (240*test D d w i+11) 0=(!(decide (cell w i=.test))) := by
  dsimp only [write,test]
  rw [D.incoming,D.incoming,(ops d a).1,(ops d a).2]
  exact ⟨rfl,rfl⟩

theorem before_write (d : Nat) {w : Data} {i : Nat} (a : i<w.length) :
    reg (Tag.load (coded d w)) false (send d w i)=true ↔ distance w i%10=5 := by
  obtain ⟨l,e,g⟩ := preserve d w i a
  have h := ratio _ _ (Nat.le_of_lt l)
  rw [g] at h
  have b := size d w
  rw [send,Tag.parity_scan (by omega) (by omega)]
  change ((coded d w).length+Tag.total (pack (record d w)) (4*i))%4=2 ↔ _
  omega

theorem held (D : Layout) (d : Nat) {w : Data} {i : Nat} (a : i<w.length) :
    let x := D.install (coded d w)
    let k := write D d w i
    (run x (240*k) 7=true ↔ distance w i%10=5) ∧
    run x (240*k) 9=run x (240*k) 7 ∧
    run x (240*k+60) 7=(run x (240*k) 7 ^^ decide (cell w i=.toggle)) := by
  have z := heads (Islands.placed (D.plan (coded d w)) false) (write D d w i)
  rw [←D.same_row,(lines D d a).1,write,(seat_data _ _ _).2] at z
  dsimp only [write]
  rw [z.1,z.2.1,z.2.2,before_write d a]
  exact ⟨Iff.rfl,rfl,rfl⟩

theorem retained (D : Layout) (d : Nat) {w : Data} {i : Nat} (a : i<w.length) :
    let x := D.install (coded d w)
    let y := run x (240*test D d w i)
    y 7=run x (240*write D d w i+60) 7 ∧ y 9=y 7 := by
  have z := heads (Islands.placed (D.plan (coded d w)) false) (test D d w i)
  have v := heads (Islands.placed (D.plan (coded d w)) false) (write D d w i)
  rw [←D.same_row,test,(seat_data _ _ _).2] at z
  rw [←D.same_row,write,(seat_data _ _ _).1,(seat_data _ _ _).2] at v
  dsimp only [test,write]
  rw [z.1,z.2.1,v.2.2,show trial d w i=send d w i+1 by unfold trial send Tag.secondSlot;omega,
    reg,(ops _ a).1,toggle_next]
  exact ⟨rfl,rfl⟩

end Rule30.Quick.Islands.Grove
