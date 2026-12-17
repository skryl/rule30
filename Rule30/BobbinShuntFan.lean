import Rule30.BobbinShuntReply

/-! An alteration before an arbitrary number of registers moves their own unaltered producers. There is no restriction on intervening registers. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false


variable {x y w : Word} {i : Index} {l r : Bank} {c d : Pair} {t u j : Nat}

theorem forward (q : Placed w i l c d) (a : w[j]?=some d.2) (b : phi i+phase j=3)
    (h : j<work l+low i) (v : Bool) :
    Placed (w.set j v) i l c (d.1,v) := by
  obtain ⟨p,z,k,_⟩ := order i c
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.getElem?_set_ne (by omega),q.lo]
  · rw [List.getElem?_set_ne (by omega),q.hi]
  · have f := slide a b v (k:=work l+loWriter i c) (by omega)
    have g := q.lpos
    simp only [ldest] at g ⊢
    omega
  have f := slide a b v (k:=work l+hiWriter i c) (by omega)
  have g := q.hpos
  have r := dates (i+1)
  simp only [hdest] at g ⊢
  omega

theorem untouched (q : SetUp w i l c d) (h : j<work l+low i) (v : Bool)
    (g : line source y t=w.set j v) : Reads y t l i d := by
  have f := (dates i).2.1
  obtain ⟨a,_⟩ := List.getElem?_eq_some_iff.mp q.b
  obtain ⟨b,_⟩ := List.getElem?_eq_some_iff.mp q.a
  rw [Reads,peek g _ (by rw [List.length_set];exact a),
    peek g _ (by rw [List.length_set];exact b),List.getElem?_set_ne (by omega),
    List.getElem?_set_ne (by omega)]
  exact ⟨q.b,q.a⟩

def both (d : Pair) : Pair := (!d.1,!d.2)
def flip (d : Pair) : Pair := (d.1,!d.2)
theorem flipped (d : Pair) : inc (flip d)=both (inc d) := by
  rcases d with ⟨p,q⟩
  cases p <;> cases q <;> rfl

structure Follower (x : Word) (t u : Nat) (i : Index) (l : Bank) (c d : Pair) : Prop where
  same : Reads x t l i d
  shifted : Sent x t u i l c (flip d)
  opposite : Reads x u l (i+1) (both (inc d))

theorem downstream (e : phase t=phi i) (q : SetUp w i l c d)
    (a : w[j]?=some d.2) (b : phi i+phase j=3) (h : j<work l+low i)
    (g : line source y t=w.set j (!d.2)) (p : u=t+w.length) :
    Follower y t u i l c d := by
  have s := send e g (forward q.toPlaced a b h (!d.2))
  rw [List.length_set,←p] at s
  refine ⟨untouched q h _ g,s,?_⟩
  rw [←flipped]
  exact s.next

theorem fan (h : Visible x (l++c::r) i t)
    (a : line source y t=(line source x t).set (work l+low i) (!(data i c).2))
    (m s : Bank) (z : Pair) (p : r=m++z::s) (b : (data i z).2=(data i c).2) :
    let u := t+(work (l++c::r)+Ring.cost i)
    Follower y t u i (l++c::m) z (data i z) := by
  let v := l++c::m
  have k : l++c::r=v++z::s := by
    rw [p]
    simp only [v,List.append_assoc,List.cons_append]
  have e : SetUp (page i (l++c::r)) i v z (data i z) := by rw [k];exact unedited i v s z
  rw [h.atWord,←b] at a
  refine downstream h.atPhase e ?_ (commands i l).1 ?_ a (by rw [pageSize])
  · rw [b];exact (unedited i l r c).b
  simp only [v,work,List.length_append,List.length_cons]
  omega


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
