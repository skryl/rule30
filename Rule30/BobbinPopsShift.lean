import Rule30.BobbinPopsMass

/-! Writing the same commands again translates all the children uniformly. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pops
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 600000

variable {s : State} {f : Stream} {i j h k m n : Nat}

theorem nextShift (q d r : Digit) : next (q+d) r=next q r+d := by
  decide +revert +kernel

theorem putShift (q d r : Digit) :
    put (q+d) r=(put q r).map (·+d) := by
  decide +revert +kernel

theorem sendShift (q d : Digit) (w : Tape) :
    (send (q+d) w).ones=(send q w).ones.map (·+d) := by
  induction w generalizing q with
  | nil => rfl
  | cons r w ih =>
    rw [send.cons,send.cons]
    simp only [pre,putShift,List.map_append,nextShift,ih]

def drift (s : State) (f : Stream) (n : Nat) : Digit :=
  (emitted s f n).write-s.write

theorem drift.eq (s : State) (f : Stream) (n : Nat) :
    s.write+drift s f n=(emitted s f n).write := by
  exact (show ∀ q r : Digit,q+(r-q)=r by decide +kernel) _ _

theorem Period.repeat (p : Period f n) (s : State) (h : Nat) :
    (emitted s f (n+h)).ones=
      (emitted s f n).ones++(emitted s f h).ones.map (·+drift s f n) := by
  rw [emitted,block.slice,p.shift,send.append]
  change (emitted s f n).ones++(send (emitted s f n).write (block f h)).ones=_
  rw [←drift.eq,sendShift]
  rfl

theorem Period.extend (p : Period f n) (a : 0<n) (L m : Nat) (d : Digit)
    (u : ∀ j<n,f (L+j+m)=f (L+j)+d) (i : Nat) : f (i+m)=f i+d := by
  let j := i+L*n-L
  have e := u (j%n) (Nat.mod_lt _ a)
  rw [show L+j%n+m=L+m+j%n by omega,p.mod,p.mod] at e
  have l := Nat.le_mul_of_pos_right L a
  rw [show L+m+j=i+m+L*n by unfold j; omega,
      show L+j=i+L*n by unfold j; omega,p.times,p.times] at e
  exact e

theorem Streamed.overlap (g : Streamed s f (s.ones.length+3*n))
    (p : Period f n) (a : 0<n) (i : Nat) :
    f (i+total f n)=f i+drift s f n := by
  refine p.extend a s.ones.length _ _ ?_ i
  intro j l
  let R := s.ones.length+2*n
  have m := total.bound f n
  have u : Streamed s f R := g.short (by unfold R;omega)
  have v : Streamed s f (n+R) := g.short (by unfold R;omega)
  have u' := u.child (i:=j) (by unfold R;omega)
  have v' := v.child (i:=total f n+j) (by unfold R;omega)
  rw [p.repeat,List.getElem?_append_right (by rw [emitted.length];omega),
      emitted.length,Nat.add_sub_cancel_left,List.getElem?_map,u'] at v'
  rw [show s.ones.length+j+total f n=s.ones.length+(total f n+j) by omega]
  exact Option.some.inj v'.symm

end Rule30.ForwardLoom.Bobbin.Fifo.Pops
