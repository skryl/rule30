import Rule30.ForwardLoomTrigger
import Rule30.Simulation

/-!
Literal input ports. Each pair occupies 141 sites. The two data bits
directly set two cells of that block. A final missing bit is zero.
Both infinite tails are independent of the input.
-/
namespace Rule30.ForwardLoom.Corridor

abbrev Word := List Bool

def count (w : Word) : Nat := (w.length+1)/2

def bit (w : Word) (i : Nat) := w[i]?.getD false

def offset (m : Nat) : Int := 141*↑m

def tile (w : Word) (n : Nat) :=
  if n%141=68 then !(bit w (2*(n/141)))
  else if n%141=71 then bit w (2*(n/141)+1) else base n

private def loop (n : Nat) (hn : 0<n) (f : Nat → Bool) : Period :=
  ⟨List.ofFn (fun i : Fin n => f i.val),by rw [List.length_ofFn];exact hn⟩

private theorem loop_read (n : Nat) (hn : 0<n) (f : Nat → Bool) (i : Nat) :
    (loop n hn f).read i=f (i%n) := by
  simp [loop,Period.read,List.get_eq_getElem]

def machine : Encoding where
  start w := offset (count w)
  data w := List.ofFn (fun i : Fin (141*count w) => tile w i.val)
  left := loop 141 (by decide) (fun i => base (-1-↑i))
  right := loop 141 (by decide) (fun i => base i)

theorem space (w : Word) : (machine.data w).length=141*count w := by
  simp [machine]

private theorem leftTail (n : Nat) : machine.left.read n=base (-1-↑n) := by
  simp only [machine,loop_read]
  apply period
  omega

private theorem rightTail (n : Nat) : machine.right.read n=base n := by
  simp only [machine,loop_read]
  apply period
  omega

theorem background (w : Word) (i : Int)
    (hi : i<offset (count w) ∨ offset (2*count w)≤i) :
    machine.row w i=base i := by
  rw [Encoding.row]
  change (if i<offset (count w) then _ else _)=_
  split
  · rw [leftTail]
    apply period
    change (-1-↑(offset (count w)-i-1).toNat:Int)%141=i%141
    unfold offset at *
    omega
  · dsimp only
    split
    · rename_i h
      rw [space] at h
      change (i-offset (count w)).toNat<141*count w at h
      unfold offset at *
      omega
    rw [rightTail,space]
    apply period
    change (↑((i-offset (count w)).toNat-141*count w):Int)%141=i%141
    unfold offset at *
    omega

theorem interior (w : Word) (n : Nat) (hn : n<141*count w) :
    machine.row w (offset (count w)+↑n)=tile w n := by
  rw [Encoding.row]
  have e : machine.start w=offset (count w) := rfl
  rw [e,if_neg (by omega)]
  dsimp only
  split
  · simp [machine,List.get_eq_getElem,show (offset (count w)+↑n-offset (count w)).toNat=n by omega]
  rename_i h
  rw [space] at h
  omega

theorem sample (w : Word) (k : Nat) (hk : k<count w) :
    let p := port (count w) k
    machine.row w (p-3)=(!bit w (2*k)) ∧ machine.row w (p-2)=true ∧
    machine.row w (p-1)=true ∧ machine.row w p=bit w (2*k+1) ∧
    machine.row w (p+1)=false := by
  have slot (n : Nat) (hn : n≤72) :
      machine.row w (port (count w) k-71+↑n)=
        if n=68 then !(bit w (2*k))
        else if n=71 then bit w (2*k+1) else base n := by
    rw [show port (count w) k-71+↑n=offset (count w)+↑(141*k+n:Nat) by
      dsimp [port,offset];omega,interior w _ (by omega),tile,
      show (141*k+n)%141=n by omega,show (141*k+n)/141=k by omega,
      period _ (↑n) (by omega)]
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show port (count w) k-3=port (count w) k-71+↑(68:Nat) by omega,slot _ (by decide)]
    rfl
  · rw [show port (count w) k-2=port (count w) k-71+↑(69:Nat) by omega,slot _ (by decide)]
    rfl
  · rw [show port (count w) k-1=port (count w) k-71+↑(70:Nat) by omega,slot _ (by decide)]
    rfl
  · rw [show port (count w) k=port (count w) k-71+↑(71:Nat) by omega,slot _ (by decide)]
    rfl
  rw [show port (count w) k+1=port (count w) k-71+↑(72:Nat) by omega,slot _ (by decide)]
  rfl

theorem neutral (w : Word) (k : Nat) (h : ∀ j<2*k, bit w j=false) (i : Int)
    (hi : i<port (count w) k-3) : machine.row w i=base i := by
  by_cases out : i<offset (count w) ∨ offset (2*count w)≤i
  · exact background w i out
  let n := (i-offset (count w)).toNat
  have eq : offset (count w)+↑n=i := by unfold offset at *;dsimp [n,offset];omega
  have bd : n<141*count w := by unfold offset at *;omega
  have lim : n<141*k+68 := by dsimp [port] at hi;dsimp [offset] at eq;omega
  have orig := interior w n bd
  rw [eq] at orig
  rw [orig,tile]
  split
  · rw [h _ (by omega),period i 68 (by dsimp [offset] at eq;omega)]
    rfl
  split
  · rw [h _ (by omega),period i 71 (by dsimp [offset] at eq;omega)]
    rfl
  apply period
  dsimp [offset] at eq
  omega

theorem blank (w : Word) (h : ∀ j, bit w j=false) : machine.row w=wall 0 := by
  funext i
  rw [wall,Int.sub_zero]
  by_cases hi : i<port (count w) (count w)-3
  · exact neutral w _ (fun j _ => h j) _ hi
  apply background
  dsimp [port] at hi
  dsimp [offset]
  omega

theorem wire (w : Word) (k : Nat) (hk : k<count w) (h : ∀ j<2*k, bit w j=false) :
    Sender (machine.row w) (port (count w) k) (bit w (2*k)) (bit w (2*k+1)) := by
  obtain ⟨lo,one,two,high,last⟩ := sample w k hk
  refine ⟨?_,lo,one,two,high,last⟩
  intro i hi
  rw [neutral w k h i hi,wall]
  apply period
  dsimp [port]
  omega

end Rule30.ForwardLoom.Corridor
