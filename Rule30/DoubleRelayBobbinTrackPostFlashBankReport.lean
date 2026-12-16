import Rule30.DoubleRelayBobbinTrackPostFlashBankRead

/-! The detector window and the payload of each rank are recovered on
every return. Later updates do not alter previous deliveries. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

def report (n r : Nat) (f : Nat → Row) :=
  ∃t<deadline n, f t (2+shift n r)=false ∧ f (t+1) (2+shift n r)=false

variable {z : Nat → Bits} {n i : Nat}

theorem Book.site (g : Book n z) (r t : Nat) (h : t≤deadline n) :
    movie n z r t (2+shift n r)=run (row (z (r+1))) t 2 := by
  have m : Covers (z (r+1)).length (start z r) (z r) := by rw [g];exact g.holds _
  have q := m.column ((g r).trans (g (r+1)).symm) t (by rwa [g])
  rw [movie,Int.add_sub_cancel]
  exact q

theorem Book.clock (g : Book n z) (r : Nat) :
    report n r (movie n z r) ↔ true ∉ z (r+1) := by
  have q := wide n
  constructor
  · rintro ⟨t,l,h,k⟩
    rw [g.site _ _ (by omega)] at h k
    exact (signal _).mp ⟨t,h,k⟩
  intro e
  have s := (clocks _).1 e |>.1.1
  rw [Column.pair,g (r+1)] at s
  refine ⟨deadline n-1,by omega,?_⟩
  rw [g.site _ _ (by omega),g.site _ _ (by omega)]
  exact s

/-- An emitted symbol is physically present before any new writes in
the next round. Its raw value is also the second head there. -/
theorem Book.reread (g : Book n z) (r : Nat) (l : i<n) :
    movie n z (r+1) (65*i+2) (pin n i+shift n (r+1)-1)=
    movie n z r (65*i+3) (pin n i+shift n r+2) :=
  (g.read (r+1) l).second.trans (g.read r l).bit.symm

/-- If there is no new update, the previous output enters the next OR gate. -/
theorem Book.stays (g : Book n z) (r : Nat) (l : i<n)
    (h : z (r+1)=z (r+2)) :
    let f := movie n z (r+1)
    let p := pin n i+shift n (r+1)
    f (65*i+13) (p-4)=(movie n z r (65*i+3) (pin n i+shift n r+2) ||
      ((z (r+1)).take i).contains true) ∧
    f (65*i+65) (p-20)=f (65*i+13) (p-4) := by
  have u := g.read (r+1) l
  dsimp only
  rw [u.carry,u.command,(g.read r l).bit]
  simp only [show r+1+1=r+2 from rfl,h]
  constructor <;> trivial

theorem recurring (v : Bits) (r : Nat) :
    report v.length r (fun t => run (row v) (period v.length*r+t)) ↔
      Halts CTS.next CTS.halted (CTS.initial Reel.program (Reel.input v)) := by
  have g : Book v.length (fun _ => v) := fun _ => rfl
  rw [show (fun t => run (row v) (period v.length*r+t))=
    movie v.length (fun _ => v) r by funext t;exact (unedited v r t).symm]
  exact (g.clock r).trans (Reel.halts v).symm

/-- The end of a window is strictly before the next one. -/
theorem order (n r : Nat) :
    period n*r+deadline n<period n*(r+1) := by
  rw [Nat.mul_succ]
  have h := large n
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
