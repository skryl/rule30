import Rule30.BobbinShuntFan
import Rule30.BobbinShuntBend

/-! One low substitution changes both next bits of all later aligned registers. Any number can be aligned by matching their initial low bits. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false


variable {x : Word} {i : Index} {l r : Bank} {c : Pair} {t : Nat}

theorem alignment (i : Index) {c z : Pair} (a : c.2=z.2) : (data i c).2=(data i z).2 := by
  rcases c with ⟨p,q⟩
  rcases z with ⟨u,v⟩
  change q=v at a
  subst v
  cases p <;> cases q <;> cases u <;> decide +revert

theorem one (h : Visible x (l++c::r) i t) :
    let v := line source x t
    let d := data i c
    force v i l (flip d)=v.set (work l+low i) (!d.2) := by
  have a := (unedited i l r c).a
  rw [h.atWord]
  dsimp only [force,flip]
  congr 1
  have f {w : Word} {j : Nat} {b : Bool} (e : w[j]?=some b) : w.set j b=w := by
    obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp e
    exact List.set_getElem_self u
  exact f a

theorem different (d : Pair) : mass d≠mass (flip d) := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> decide

def Broadcast (x : Word) (t u : Nat) (i : Index) (l r : Bank) (c : Pair) :=
  let d := data i c
  let v := (line source x t).set (work l+low i) (!d.2)
  (∃y,line source y t=v) ∧
  ∀y,line source y t=v →
    Link y t u i l c (flip d) ∧
    phase (u+(line source y u).length)≠phi (i+1+1) ∧
    ∀ (m s : Bank) (z : Pair), r=m++z::s → z.2=c.2 →
      Follower y t u i (l++c::m) z (data i z)

theorem broadcast (h : Visible x (l++c::r) i t) :
    Broadcast x t (t+(work (l++c::r)+Ring.cost i)) i l r c := by
  obtain ⟨a,b⟩ := variations h (flip (data i c))
  rw [one h] at a b
  refine ⟨a,?_⟩
  intro y g
  have q := (bend h (y:=y) (d:=flip (data i c)) (by rw [one h];exact g)).2
  exact ⟨b y g,fun e => different _ (q.mp e),
    fun m s z p v => fan h g m s z p (alignment i v)⟩


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
