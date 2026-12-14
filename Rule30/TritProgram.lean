import Rule30.TritDock
namespace Rule30.TritLatch
open Packet Packet.Machine Latched

def extent (d : Nat) := span linker+143*d

theorem outside (d t i : Nat) : back t d (extent d+i)=col (296+i) 0 := by
  induction d generalizing i t with
  | zero => exact background linker i
  | succ d ih =>
    rw [back,show extent (d+1)+i+1=extent d+144+i by unfold extent;omega,
      track _ _ _ (ih (t+1))]

abbrev Commands := List (Fin 3)
abbrev Loader := List Bool → Fin 3 × Commands

def future (u : Commands) := stream u (fun _ => (0:Fin 3))

def raw (s : Fin 3) (u : Commands) : Row := fun i =>
  trit.initial s (future u) (i-origin u.length)

theorem prepared (s : Fin 3) (u : Commands) :
    trit.Ready (raw s u) (origin u.length) s (future u) := by
  have p := trit.initialized trit_valid s (future u)
  constructor
  · intro i hi
    rw [p.reg i hi,raw]
    congr 1
    omega
  intro k i hi
  rw [p.tape k i hi,raw,Packet.Machine.start,Packet.Machine.start]
  congr 1
  omega

def first (m : Nat) : Int := 1-216*(m:Int)-extent (216*m)

private def data (s : Fin 3) (u : Commands) :=
  let m := u.length
  let d := 216*m
  let n := extent d
  List.ofFn fun j : Fin (n+326*m+16) =>
    if j.val < n then back 0 d (n-1-j.val) else raw s u (first m+j.val)

def encoding (load : Loader) : Encoding where
  left := Latched.encode.left
  right := ⟨[false],by decide⟩
  start w := first (load w).2.length
  data w := data (load w).1 (load w).2

theorem controls (load : Loader) (w : List Bool) :
    Controller ((encoding load).row w) (216*(load w).2.length) 0 := by
  let m := (load w).2.length
  intro n
  simp only [Encoding.row,encoding]
  split
  · rename_i h
    rw [left_at]
    unfold first at *
    rw [←outside (216*(load w).2.length) 0]
    congr 1
    omega
  rename_i h
  unfold first at h
  simp only [data,List.length_ofFn]
  rw [dif_pos (by unfold first;omega)]
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  rw [if_pos (by unfold first;omega)]
  congr 1
  unfold first
  omega

theorem carries (load : Loader) (w : List Bool) :
    Same ((encoding load).row w) (raw (load w).1 (load w).2) (216*(load w).2.length) := by
  intro i hi
  simp only [Encoding.row,encoding]
  rw [if_neg (by unfold first;omega)]
  simp only [data,List.length_ofFn]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [if_neg (by unfold first;omega)]
    congr 1
    unfold first
    omega
  rename_i h
  simp only [Period.read,raw]
  rw [trit.initial_right _ _ (i-origin (load w).2.length) (by
    change 16≤_
    unfold origin
    unfold first at h
    omega)]
  simp

theorem activated (load : Loader) (w : List Bool) (b : Bool)
    (q : trit.execute (load w).1 (load w).2=stateBit b) (t : Nat) :
    let d := 216*(load w).2.length
    pulse.fires (run ((encoding load).row w) t) ↔
      d+21≤t ∧ (t-(d+21))%17=0 ∧ b=true := by
  exact delivers (controls load w) (carries load w) (prepared _ _)
    ((trit.advance_execute _ _ _).trans q) t

def loader (δ : Bool → Fin 3 → Fin 3) (s : Fin 3) (accept : Fin 3 → Bool) : Loader :=
  fun w => (s,Trit.compile δ w ++ Trit.letter (fun r => stateBit (accept r)))

theorem automatic (δ : Bool → Fin 3 → Fin 3) (s : Fin 3) (accept : Fin 3 → Bool)
    (w : List Bool) (t : Nat) :
    let load := loader δ s accept
    let d := 216*(load w).2.length
    pulse.fires (run ((encoding load).row w) t) ↔
      d+21≤t ∧ (t-(d+21))%17=0 ∧ accept (Trit.eval δ s w)=true := by
  apply activated
  simp only [loader,execute_append,Trit.execute_compile]
  exact (Trit.realize _).2 _

theorem accepts (δ : Bool → Fin 3 → Fin 3) (s : Fin 3) (accept : Fin 3 → Bool)
    (w : List Bool) :
    pulse.eventually ((encoding (loader δ s accept)).row w) ↔ accept (Trit.eval δ s w)=true := by
  constructor
  · rintro ⟨t,hit⟩
    exact ((automatic δ s accept w t).mp hit).2.2
  intro hit
  let d := 216*(loader δ s accept w).2.length
  exact ⟨d+21,(automatic δ s accept w _).mpr ⟨Nat.le_refl _,by rw [Nat.sub_self],hit⟩⟩


/-- The entire receiver agrees for any two programs of the same length.
Neither the incoming state nor the packet identities influence any of its bits. -/
theorem independent (f g : Loader) (w z : List Bool)
    (same : (f w).2.length=(g z).2.length)
    (i : Int) (hi : i≤ -216*((f w).2.length:Int)) :
    (encoding f).row w i=(encoding g).row z i := by
  have h := controls f w
  have k := controls g z
  rw [←same] at k
  let d := 216*(f w).2.length
  let n := (-(d:Int)-i).toNat
  have eq : -(d:Int)-n=i := by unfold n d;omega
  exact (congrArg ((encoding f).row w) eq.symm).trans
    (((h n).trans (k n).symm).trans (congrArg ((encoding g).row z) eq))

/-- All earlier packet checkpoints remain ordinary trit registers. -/
theorem prefix_state (load : Loader) (w : List Bool) (k : Nat) (hk : k≤(load w).2.length) :
    let j := origin ((load w).2.length-k)
    let t := 216*k
    let s := trit.advance (load w).1 (future (load w).2) k
    Has (run ((encoding load).row w) t) j 16 (trit.state s) := by
  dsimp only
  let m := (load w).2.length
  have v := ((prepared (load w).1 (load w).2).run trit_valid k).reg
  have e : trit.position (origin m) k=origin (m-k) := by
    change origin m+(k:Int)*((216:Int)-326)=_
    rw [show (216:Int)-326= -110 by decide]
    unfold origin m
    omega
  rw [e,show trit.ticks=216 by rfl] at v
  have u := (carries load w).run (t:=216*k) (by omega)
  intro i hi
  rw [u _ (by unfold origin;omega)]
  exact v i hi

end Rule30.TritLatch
