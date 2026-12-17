import Rule30.TrackFlagRegistersCore

/-! Concrete packet registers for the finite checker. The program
is fixed read-only data. A completed packet consumes at most one
symbol of one appendant. -/
namespace Rule30.TrackFlag.Slate.Registers
set_option Elab.async false
set_option maxHeartbeats 2200000

structure Buffer (p : CTS.Program) where
  core : Core p
  index : Fin 16
  value : Fin 65536

variable {p : CTS.Program}

def fresh (p : CTS.Program) : Buffer p := ⟨origin p,0,0⟩

def decode (r : Core p) (z : Nat) : Core p :=
  let u := if z/1024%2=1 then origin p else r
  let v := if z/512%2=1 then launch u (z%8) else u
  consume v (z/8%8) (z/64%8)

def push (r : Buffer p) (b : Bool) : Buffer p × Bool :=
  let z := 2*r.value.val+b.toNat
  if h : r.index.val<15 then
    (⟨r.core,⟨r.index.val+1,by omega⟩,⟨z%65536,Nat.mod_lt _ (by decide)⟩⟩,false)
  else
    let q := decode r.core z
    (⟨q,0,0⟩,decide (z/2048=1) && done q)

def image (r : Buffer p) : Pipe p := ⟨project r.core,r.index,r.value⟩

theorem clear (p : CTS.Program) : image (fresh p)=ready (init p) := by
  rw [image,fresh,ready]
  simp only [idle]

theorem decoded (r : Core p) (z : Nat) : project (decode r z)=unpack (project r) z := by
  simp only [decode,unpack,consumed]
  split <;> split <;> simp only [launched,idle] <;> rfl

theorem pushed (r : Buffer p) (b : Bool) :
    (image (push r b).1,(push r b).2)=feed (image r) b := by
  simp only [push,image,feed]
  split
  · rfl
  simp only [ready,closed,decoded,Prod.mk.injEq,true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]

end Rule30.TrackFlag.Slate.Registers
