import Rule30.DoubleRelayBobbinTrackPostFlashBankEcho

/-! Reuse the same ranks at every dyadic return. Adjacent movies
share the entire row at their seam. Equal consecutive words need
no intervention, either on the data rays or anywhere else. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
set_option Elab.async false
variable {u v : Bits} {x y : Row} {i n : Nat}

private theorem fixed (v : Bits) (t : Nat) :
    patch v (t+1) (run (row v) (t+1))=run (row v) (t+1) := by
  have g := ordinary v (t+1)
  rw [play,ordinary] at g
  exact g

theorem Covers.pass (h : Covers v.length x v) (t : Nat) : play x v t=run x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [play,ih,show Rule30.step (run x t)=run x (t+1) from rfl]
    funext j
    by_cases l : ↑(t+1:Nat)-↑(deadline v.length)≤j
    · have g : run x (t+1) j=run (row v) (t+1) j :=
        light_cone (fun k a _ => h _ (by omega))
      rw [samePatch _ _ j g,fixed,g]
    rw [patch]
    split
    next g =>
      split
      next e =>
        have u := wide v.length
        unfold dateAt at e
        simp only [overwrite,pin,if_neg (show j≠east v.length-27*↑((t+1)/65:Nat)-2 by omega),
          if_neg (show ¬(j=east v.length-27*↑((t+1)/65:Nat)-1 ∨
            j=east v.length-27*↑((t+1)/65:Nat)+2) by omega)]
      rfl
    rfl

def Book (n : Nat) (z : Nat → Bits) := ∀r,(z r).length=n

/-- The board at the start of each service period in its local coordinates. -/
def start (z : Nat → Bits) : Nat → Row
  | 0 => row (z 0)
  | r+1 => next (start z r) (z (r+1))

def shift (n r : Nat) : Int := ↑(period n*r)
def showAt (z : Nat → Bits) (r : Nat) (t : Nat) :=
  play (start z r) (z (r+1)) t

def movie (n : Nat) (z : Nat → Bits) (r : Nat) (t : Nat) : Row :=
  fun j => showAt z r t (j-shift n r)

variable {z : Nat → Bits}

theorem Book.holds (g : Book n z) (r : Nat) : Covers n (start z r) (z r) := by
  induction r with
  | zero => exact fun _ _ => rfl
  | succ r ih =>
    rw [start,←g (r+1)]
    exact Covers.next (by rwa [g]) ((g r).trans (g (r+1)).symm)

theorem Book.continue (g : Book n z) (r : Nat) :
    movie n z (r+1) 0=movie n z r (period n) := by
  funext j
  rw [movie,showAt,play,start,next,movie,showAt,g]
  rw [show j-shift n (r+1)+↑(period n)=j-shift n r by
      unfold shift;rw [Nat.mul_succ];omega]

theorem begins (n : Nat) (z : Nat → Bits) : movie n z 0 0=row (z 0) := by
  funext j
  simp [movie,showAt,start,shift,play]

theorem Book.rest (g : Book n z) (r : Nat) (h : z r=z (r+1)) (t : Nat) :
    movie n z r t=run (movie n z r 0) t := by
  have u : Covers (z (r+1)).length (start z r) (z (r+1)) := by
    rw [←h,g]
    exact g.holds r
  funext j
  unfold movie showAt
  rw [play,u.pass,Recurrent.translate]

theorem Book.away (g : Book n z) (r t : Nat)
    (h : ∀i<n,t+1≠dateAt i) :
    movie n z r (t+1)=Rule30.step (movie n z r t) := by
  have q : showAt z r (t+1)=Rule30.step (showAt z r t) := by
    rw [showAt,play,patch]
    split
    next e =>
      rw [if_neg (h _ (by rwa [g] at e))]
      rfl
    rfl
  funext j
  unfold movie
  rw [q,Rule30.step,Rule30.step,
      show j-shift n r-1=j-1-shift n r by omega,show j-shift n r+1=j+1-shift n r by omega]

theorem Book.change (g : Book n z) (r : Nat) (h : i<n) :
    let t := 65*i+2
    let j := pin n i+shift n r
    let c := (z (r+1))[i]'(by rwa [g])
    movie n z r (t+1)=overwrite (Rule30.step (movie n z r t)) j c := by
  have q : showAt z r (65*i+2+1)=overwrite (Rule30.step (showAt z r (65*i+2)))
      (pin n i) ((z (r+1))[i]'(by rwa [g])) := by
    rw [showAt,play,patch,dif_pos (show (65*i+2+1)/65<(z (r+1)).length by rw [g];omega),
        if_pos (by unfold dateAt;omega)]
    simp only [g (r+1),showAt,show (65*i+2+1)/65=i by omega]
  funext j
  unfold movie
  rw [q,overwrite,overwrite,Rule30.step,Rule30.step,
    show j-shift n r-1=j-1-shift n r by omega,show j-shift n r+1=j+1-shift n r by omega]
  simp only [show j-shift n r=pin n i-2 ↔ j=pin n i+shift n r-2 by omega,
    show j-shift n r=pin n i-1 ↔ j=pin n i+shift n r-1 by omega,
    show j-shift n r=pin n i+2 ↔ j=pin n i+shift n r+2 by omega]

theorem unedited (v : Bits) (r t : Nat) :
    movie v.length (fun _ => v) r t=run (row v) (period v.length*r+t) := by
  have g : Book v.length (fun _ => v) := fun _ => rfl
  have b : movie v.length (fun _ => v) r 0=run (row v) (period v.length*r) := by
    induction r with
    | zero => rw [begins,Nat.mul_zero,run]
    | succ r ih => rw [g.continue,g.rest r rfl,ih,Nat.mul_succ,run_add]
  rw [g.rest r rfl,b,run_add]

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
