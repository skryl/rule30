import Rule30.PentaTollSwiftLineQueue

/-! An intrinsic delayed channel, with arbitrary initial data in
the first D slots. The offset after skipping j slots is D+8j.
Thus consuming a complete frame multiplies the offset by nine. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
open Eye (record merge)
set_option Elab.async false
variable {α : Type} (c : Code α)

structure Channel (u v : Nat → Bool) (d : Nat) : Prop where
  pos : 0<d
  aligned : ∃i,d=c.period*i
  copy : ∀k t,t<3 → (u (d+3*k+t)=true ↔ t=c.tritAt (k/3) ∧ v k=true)
  label : ∀k,v k=true → c.address (d+3*k+c.tritAt (k/3))=c.target k

variable {c} {w : List α} {u v : Nat → Bool} {d j : Nat}

theorem reposition {s : Nat} (pos : 0<d) (a : ∃i,d=c.period*i)
    (b : ∃i,j=c.period*i)
    (copy : ∀k t,t<3 → 3*j≤k → (u (d+3*k+t)=true ↔ t=c.tritAt (k/3) ∧ v k=true))
    (label : ∀k,v k=true → c.address (d+3*k+c.tritAt (k/3))=c.target k)
    (e : s=d+8*j) :
    c.Channel (fun i => u (j+i)) (fun k => v (3*j+k)) s := by
  obtain ⟨n,g⟩ := a
  obtain ⟨m,h⟩ := b
  have same (k : Nat) : c.tritAt ((3*j+k)/3)=c.tritAt (k/3) := by
    rw [show (3*j+k)/3=k/3+j by omega,h,c.sameTrit]
  refine ⟨by omega,⟨n+m*8,by rw [Nat.mul_add,←Nat.mul_assoc,←g,←h];omega⟩,?_,?_⟩
  · intro k t l
    rw [show j+(s+3*k+t)=d+3*(3*j+k)+t by omega,copy _ _ l (by omega),same]
  intro k l
  have f := label (3*j+k) l
  rw [same,show d+3*(3*j+k)+c.tritAt (k/3)=(s+3*k+c.tritAt (k/3))+j by omega,
    target,show (3*j+k)/3=k/3+j by omega,show (3*j+k)%3=k%3 by omega,h,
    c.sameAddress,c.sameAddress] at f
  exact f

theorem Line.channel (l : c.Line w u v) (act : ∀k,v k=true → u (k/3)=true) :
    let n := c.period*w.length
    c.Channel (fun i => u (n+i)) (fun k => v (3*n+k)) (c.period+8*n) := by
  apply reposition c.pos ⟨1,(Nat.mul_one _).symm⟩ ⟨_,rfl⟩ l.copy _ rfl
  intro k g
  have h := l.read act _ g
  rwa [route,Nat.mul_one] at h

namespace Channel
variable (h : c.Channel u v d)
include h

theorem shift (a : ∃i,j=c.period*i) :
    c.Channel (fun i => u (j+i)) (fun k => v (3*j+k)) (d+8*j) :=
  reposition h.pos h.aligned a (fun k t b _ => h.copy k t b) h.label rfl

theorem silent (act : ∀k,v k=true → u (k/3)=true) (l : u j=false) : u (d+9*j)=false := by
  apply Bool.eq_false_iff.mpr
  intro s
  have w := h.copy (3*j) 0 (by decide)
  rw [Nat.add_zero,show 3*(3*j)=9*j by omega] at w
  have z := act _ (w.mp s).2
  rw [show 3*j/3=j by omega,l] at z
  contradiction

theorem chunk (k : Nat) :
    record c.address u (d+3*k) 3=record c.target v k 1 := by
  obtain ⟨n,g⟩ := h.aligned
  rw [g]
  exact copiedChunk k n (fun t l => by rw [←g];exact h.copy _ _ l)
    (fun a => by rw [route,←g];exact h.label _ a)

theorem transcript (k m : Nat) :
    record c.address u (d+3*k) (3*m)=record c.target v k m := by
  induction m with
  | zero => rw [Nat.mul_zero];rfl
  | succ m ih =>
    rw [Nat.mul_succ,merge,show d+3*k+3*m=d+3*(k+m) by omega,
      h.chunk,ih,merge c.target _ k m 1]

end Channel
end Rule30.Penta.Toll.Swift.Nine.Code
