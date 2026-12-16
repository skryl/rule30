import Rule30.PentaTollSwiftBootFIFOBlock

/-! A second return on all four words. The B=false cases here use
different eastern words for the two A values. This is a finite
encoding test. The common-tail experiment in FIFOBlock is the
test of storage of an isolated first bit. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.FIFO
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

def extra := List.ofFn (fun i : Fin 16 => decide (i.val=4 ∨ i.val=15))
def prepare (a b : Bool) := if b then tag true else if a then extra else echo
def ExtraTest :=
  let x := trial false 3 true extra
  seen x 1=false ∧ seen x 2=true ∧ seen x 3=false

variable (e : EchoTest) (p : Across) (f : ExtraTest)
include e p f

theorem encoded (a b : Bool) :
    let x := raw a (prepare a b)
    seen x 0=a ∧ seen x 1=b ∧ seen x 2=a ∧ seen x 3=b := by
  refine ⟨start _ _ _,?_⟩
  cases b with
  | true => exact p.trace a true
  | false =>
    cases a with
    | false =>
      have t (j : Nat) (l : j≤3) : seen (raw false echo) j=false :=
        (finite false 3 false echo j l).symm.trans (e false j l)
      exact ⟨t 1 (by decide),t 2 (by decide),t 3 (by decide)⟩
    | true =>
      dsimp only [ExtraTest] at f
      rw [finite false 3 _ _ 1 (by decide),finite false 3 _ _ 2 (by decide),
        finite false 3 _ _ 3 (by decide)] at f
      exact f

theorem attached (a b : Bool) : Attached false (raw a (prepare a b)) 2 2 := by
  obtain ⟨u,v,w,z⟩ := encoded e p f a b
  apply (criterion (armed false a (prepare a b)) _ _).mpr
  intro k l
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact w.trans u.symm
  exact z.trans v.symm

theorem rotate (a b : Bool) :
    let x := raw a (prepare a b)
    queue false x 2 0=[a,b] ∧ queue false x 2 1=[b,a] ∧ queue false x 2 2=[a,b] ∧
      run x 834444 220=run x 69889 (-1) ∧ run x 1251666 220=run x 487111 (-1) := by
  let x := raw a (prepare a b)
  have h := attached e p f a b
  obtain ⟨u,v,w,z⟩ := encoded e p f a b
  have t (j : Nat) (l : j≤2) : queue false x 2 j=[seen x j,seen x (j+1)] := by
    rw [h.known (by decide) j (by simpa [width] using l)]
    rw [pending,show 2+(width false-1)*j=2 by simp [width]];rfl
  exact ⟨(t 0 (by decide)).trans (by rw [u,v]),(t 1 (by decide)).trans (by rw [v,w]),
    (t 2 (by decide)).trans (by rw [w,z]),h 0 (by decide),h 1 (by decide)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.FIFO
