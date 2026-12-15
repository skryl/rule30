import Rule30.ForwardLoomSeamVisit

/-! A direct link from the raw transfer to the gate and from a
one-cell change at that gate to the revised future execution. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

variable {u : Word} {q : Bool} {n : Nat} (h : Prefix u q n)
include h

theorem Prefix.delivery (v : Word) :
    let z := seed (u++v)
    let y := run z (readTime u-1)
    let x := run z (readTime u)
    y (-1)=(!arg v) ∧ y 0=true ∧ x 0=arg v ∧ x 1=false ∧ x 2=q ∧
      optional x=issued (after (start (u++v)) (4*u.length)) ∧
      run x 1 1=(arg v ^^ q) := by
  obtain ⟨r,g,F⟩ := h.station
  have e := send_bit g (stay v) (arg v)
  rw [Bool.not_not] at e
  dsimp only
  rw [raw_issue,readTime,show 20*u.length+4-1=20*u.length+3 by omega,
    run_add,run_add _ (20*u.length), (F v).eq,machine,shape,behind]
  exact e

theorem Prefix.edit (b : Bool) (v : Word) :
    changeOne (run (seed (u++b::v)) (readTime u+1))=
      run (seed (u++(!b)::v)) (readTime u+1) := by
  obtain ⟨r,g,F⟩ := h.station
  obtain ⟨s,k,t⟩ := toggle g
  rw [readTime,run_add _ (20*u.length+4),run_add _ (20*u.length+4),run_add _ (20*u.length),
    run_add _ (20*u.length),(F _).eq,(F _).eq,machine,machine,shape,shape,
    (t _).eq,(t _).eq]
  exact switch k (script v) b

theorem Prefix.ready (v : Word) :
    ∃x,Holds x q ∧ Gap (seed (u++v)) (readTime u) (wire (stay v) (arg v) x) := by
  obtain ⟨r,g,F⟩ := h.station
  obtain ⟨x,k,t⟩ := lock v r q g
  rw [behind] at t
  exact ⟨_,k,(F v).trans t⟩

theorem Prefix.vacancy (v : Word) :
    let z := seed (u++false::v)
    let x := run z (readTime u)
    let y := run x 16
    optional x=[] ∧ x 2=q ∧ y 0=false ∧ y 1=false ∧ y 2=q ∧
      Gap x 16 y := by
  obtain ⟨r,g,f⟩ := h.ready (false::v)
  obtain ⟨y,a,t⟩ := idle g (script v)
  have z : run (wire (stay (false::v)) (arg (false::v)) r) 16=cell (script v) y := t.eq
  obtain ⟨b,c,_⟩ := bank_data a (script v)
  dsimp only
  rw [f.eq,z]
  have l := meets g (script v) false
  exact ⟨l.2.2.2.1,l.2.2.1,sensor v,b,c,t⟩

end Rule30.ForwardLoom.Seam
