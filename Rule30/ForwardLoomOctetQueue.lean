import Rule30.ForwardLoomOctetRun

/-! Eight physical admissions on one orbit. Age zero is the new
bit. After seven more commands that bit is locally recoverable as
age seven. At age two, four ticks into the turn, it reappears
literally at the very site where it was issued. -/
namespace Rule30.ForwardLoom.Octet

variable {x y : Row} {p : Program} {n k j : Nat}

theorem Station.admit (g : Station x p n) (k : Nat) :
    pin x (k+1)=(pin x k ^^ p (n+k)) := by
  obtain ⟨r,b,h⟩ := (g.after k).block
  rw [pin,pin,add,h.live]
  exact (action (g.after k).base h).2.live

theorem Station.shift (g : Station x p n) (l : j<7) :
    age (frame x 1) (j+1)=age x j := by
  obtain ⟨r,b,h⟩ := g.block
  have e := (action g.base h).2
  rw [e.read]
  cases j with
  | zero => rw [(shifted r b).1,age,h.live]
  | succ j => rw [h.read];exact (shifted r b).2 ⟨j,by omega⟩

theorem Station.wait (g : Station x p n) (k j : Nat) (l : j<8) :
    age (frame x (k+j)) j=pin x k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [←Nat.add_assoc,add,(g.after (k+j)).shift (by omega)]
    exact ih (by omega)

theorem Station.eight (g : Station x p n) (k : Nat) (j : Fin 8) :
    age (frame x (k+7)) j.val=pin x (k+(7-j.val)) := by
  have w := g.wait (k+(7-j.val)) j.val j.isLt
  rwa [show k+(7-j.val)+j.val=k+7 by omega] at w

theorem Station.four (g : Station x p n) (k : Nat) :
    let z := frame x (k+3)
    z 0=pin x (k+3) ∧ z 2=pin x (k+2) ∧ z 14=pin x (k+1) ∧ (!z 19)=pin x k := by
  obtain ⟨_,_,h⟩ := (g.after (k+3)).block
  dsimp only
  rw [←h.raw.2.1,←h.raw.2.2.1,←h.raw.2.2.2]
  exact ⟨rfl,g.wait (k+2) 1 (by decide),g.wait (k+1) 2 (by decide),g.wait k 3 (by decide)⟩

theorem Station.returned (g : Station x p n) (k : Nat) :
    run x (10*k+24) (origin k)=pin x k ∧
    run x (10*k+33) (origin k-2)=pin x k := by
  obtain ⟨_,_,a⟩ := (g.after (k+2)).block
  obtain ⟨_,_,b⟩ := (g.after (k+3)).block
  have h := a.delay.1.trans (g.wait k 2 (by decide))
  have e := b.delay.2.trans (g.wait k 3 (by decide))
  rw [frame,view_run,view,←run_add,show 10*(k+2)+4=10*k+24 by omega,
    show origin (k+2)+16=origin k by unfold origin;omega] at h
  rw [frame,view_run,view,←run_add,show 10*(k+3)+3=10*k+33 by omega,
    show origin (k+3)+22=origin k-2 by unfold origin;omega] at e
  exact ⟨h,e⟩

def differences (s : Nat → Bool) : Program := fun k => s k ^^ s (k+1)

theorem independent (s : Nat → Bool) (k : Nat) :
    pin (board (differences s) (s 0)) k=s k := by
  induction k with
  | zero =>
    rw [pin,first,board,if_neg (by decide),Int.toNat_zero,(direct _ _).1]
  | succ k ih =>
    rw [(start _ _).admit,ih,differences,Nat.zero_add]
    exact (by decide : ∀a b : Bool,(a ^^ (a ^^ b))=b) _ _

theorem stored (s : Nat → Bool) (k : Nat) (j : Fin 8) :
    age (frame (board (differences s) (s 0)) (k+7)) j.val=s (k+(7-j.val)) := by
  rw [(start _ _).eight,independent]

end Rule30.ForwardLoom.Octet
