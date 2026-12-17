import Rule30.BobbinShuntReply

/-! The altered sum changes the actual width of the next queue and its ending phase. Equality of the two sums is also sufficient for equal phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false


variable {x y w : Word} {i : Index} {l r : Bank} {c d : Pair} {t u : Nat}

def mass (d : Pair) := d.1.toNat+d.2.toNat

theorem weight (q : SetUp w i l c d) (e : Pair) :
    tally (phi i) (force w i l e)+mass d=tally (phi i) w+mass e := by
  obtain ⟨a,b⟩ := commands i l
  have f := change q.a b e.1
  have m := (dates i).2.1
  have s : (w.set (work l+high i) e.1)[work l+low i]?=some d.2 := by
    rw [List.getElem?_set_ne (by omega),q.b]
  have g := change s a e.2
  unfold mass force
  omega

theorem measure (a : line source x t=w) (b : phase t=phi i) (e : u=t+w.length) :
    (line source x u).length=tally (phi i) w := by
  have g := produced x t
  rw [read,a,b,←e] at g
  rw [g]
  rfl

theorem equalPhase {m n : Nat} {a b : Pair} (e : m+mass a=n+mass b) :
    phase (u+m)=phase (u+n) ↔ mass a=mass b := by
  have s (z : Pair) : mass z≤2 := by
    rcases z with ⟨p,q⟩
    cases p <;> cases q <;> decide
  have p := s a
  have q := s b
  exact ⟨fun h => by have v := congrArg Fin.val h;unfold phase at v;dsimp only at v;omega,
    fun h => by rw [show m=n by omega]⟩

theorem bend (h : Visible x (l++c::r) i t)
    (a : line source y t=force (line source x t) i l d) :
    let u := t+(work (l++c::r)+Ring.cost i)
    let v := line source y u
    let w := line source x u
    v.length+mass (data i c)=w.length+mass d ∧
    (phase (u+v.length)=phi (i+1+1) ↔ mass (data i c)=mass d) := by
  rw [h.atWord] at a
  let u := t+(work (l++c::r)+Ring.cost i)
  have e : u=t+(page i (l++c::r)).length := by rw [pageSize]
  have f := measure h.atWord h.atPhase e
  have g := measure a h.atPhase (by rw [forceSize];exact e : u=_)
  have q := weight (unedited i l r c) d
  rw [←f,←g] at q
  have z : phase (u+(line source x u).length)=phi (i+1+1) := by
    rw [(turn h).atWord,pageSize]
    exact (turn (turn h)).atPhase
  have p := equalPhase (u:=u) q
  rw [z] at p
  exact ⟨q,p⟩


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
