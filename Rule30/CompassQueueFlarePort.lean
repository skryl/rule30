import Rule30.CompassQueueFlareGate
import Rule30.CompassQueueFlareSend

/-! Two samples at one site suffice. Before the first release,
the pair must be 11. A low on either of the two ticks launches
the return. This statement includes unbounded waiting. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
open Center.Masks (word_next)

def low (x : Row) (a : Int) (j : Nat) :=
  run x (11*j+10) (a+3)=false ∨ run x (11*j+11) (a+3)=false

def firstLow (x : Row) (a : Int) (j : Nat) := low x a j ∧ ∀ k<j,¬low x a k

variable {x : Row} {a : Int} {n k : Nat}

/-- Seven columns retain the correlation between the two
samples. A width-four overapproximation alone loses it. -/
def inlet : Nat → Nat
  | 0 => 0x1000100010001000100010001000100
  | 1 => 0x10001000100010000000100010001000
  | 2 => 0x400040004000400000004000400040
  | 3 => 0x4040400000404000404000000040400
  | 4 => 0x88000000880008008000080088000800
  | 5 => 0x2000202020002020000020202000202
  | 6 => 0x40044004400040040004400040004004
  | 7 => 0x80088800800880080000880080088
  | 8 => 0x20200222200202222220000220020220
  | 9 => 0x44041014441050101404401040105010
  | 10 => 0x404840088048484840c0004880484848
  | _ => 0

private theorem checked : ∀ j : Fin 10,
    Fixed 7 (47+39*↑j.val) (inlet j.val) (inlet (j.val+1)) := by decide +kernel

theorem Armed.path (h : Armed x a) (t : Nat) (b : t≤10) :
    Band (run x t) a (47+39*↑t) 7 (inlet t) := by
  induction t with
  | zero =>
    have u : ∀ v : Fin 128,v.val%16=8 → (inlet 0).testBit v.val=true := by
      decide +kernel
    have s : word x a 7%64=word x a 6 := crop ..
    have z : word x a 6%32=word x a 5 := crop ..
    have e : word x a 5%16=8 := (crop x a 4).trans h.2
    refine ⟨h.1,u ⟨word x a 7,short x a 7⟩ ?_⟩
    dsimp
    omega
  | succ t ih =>
    have v := (ih (by omega)).next (fixed (by decide) (checked ⟨t,by omega⟩))
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show (47:Int)+39*↑t+39=47+39*↑(t+1:Nat) by omega] at v
    exact v

private theorem read (h : Band x a (47+39*10) 7 (inlet 10)) :
    word (Rule30.step x) a 4≠8 ↔ x (a+3)=false ∨ Rule30.step x (a+3)=false := by
  have f : ∀ v : Fin 128,(inlet 10).testBit v.val=true →
      let u := pass 4 (47+39*10) false (v.val%32)
      (u≠8 ↔ v.val.testBit 3=false ∨ u.testBit 3=false) := by decide +kernel
  have y : word x a 7%64=word x a 6 := crop ..
  have g : word x a 6%32=word x a 5 := crop ..
  have e : word x a 7%32=word x a 5 := by omega
  have u := f ⟨word x a 7,short ..⟩ h.2
  have z : word (Rule30.step x) a 4=pass 4 (47+39*10) false (word x a 5) := by
    have m := word_next x (a-1) 4
    rw [Int.sub_add_cancel,h.1 _ (by omega),show 47+39*10+(a-1-a)=47+39*10-1 by omega] at m
    exact m
  dsimp only at u
  rw [e,←z,word_bit _ _ (by decide),word_bit _ _ (by decide)] at u
  exact u

theorem Armed.aperture (h : Armed x a) :
    word (run x 11) a 4≠8 ↔
      run x 10 (a+3)=false ∨ run x 11 (a+3)=false :=
  read (h.path 10 (by decide))

theorem Armed.test (h : Armed x a) (b : ∀ j≤k,¬release x a j) :
    release x a (k+1) ↔ low x a k := by
  rw [release,low,Nat.mul_succ,run_add,run_add]
  exact (h.hold b).aperture

theorem Armed.before (h : Armed x a) :
    (∀ j≤k,¬release x a j) ↔ ∀ j<k,¬low x a j := by
  induction k with
  | zero =>
    refine ⟨fun _ i e => False.elim (by omega),fun _ j hj => ?_⟩
    rw [show j=0 by omega]
    exact fun u => u h.2
  | succ k ih =>
    constructor
    · intro e j hj z
      exact e (j+1) (by omega) ((h.test (fun i hi => e i (by omega))).mpr z)
    intro e j hj
    have w := ih.mpr (fun i hi => e i (by omega))
    by_cases g : j≤k
    · exact w _ g
    rw [show j=k+1 by omega,h.test w]
    exact e _ (by omega)

theorem Armed.pulse (h : Armed x a) :
    onset x a (k+1) ↔ firstLow x a k := by
  constructor
  · intro e
    have g : ∀ j≤k,¬release x a j := fun j hj => e.2 _ (by omega)
    exact ⟨(h.test g).mp e.1,h.before.mp g⟩
  intro e
  have g := h.before.mpr e.2
  exact ⟨(h.test g).mpr e.1,fun i hi => g _ (by omega)⟩

theorem Armed.time (h : Armed x (site n)) (t : Nat) :
    first x t ↔ ∃ k,firstLow x (site n) k ∧ t=11*k+11+flightTime n := by
  rw [h.exact]
  constructor
  · rintro ⟨k,v,e⟩
    cases k with
    | zero => exact False.elim (v.1 h.2)
    | succ k => exact ⟨k,h.pulse.mp v,by omega⟩
  rintro ⟨k,v,e⟩
  exact ⟨k+1,h.pulse.mpr v,by omega⟩

theorem Armed.heard (h : Armed x (site n)) :
    rings x ↔ ∃ k,low x (site n) k := by
  rw [h.detector]
  constructor
  · intro g
    obtain ⟨k,z⟩ := earliest g
    cases k with
    | zero => exact False.elim (z.1 h.2)
    | succ k => exact ⟨k,(h.pulse.mp z).1⟩
  rintro ⟨k,z⟩
  apply Classical.byContradiction
  intro e
  exact (h.before (k:=k+1)).mp (fun j _ y => e ⟨j,y⟩) k (by omega) z

def remote (n r : Nat) := n+9+11*r

theorem Socket.armed {r : Nat} (h : Socket x (remote n r)) : Armed x (site n) := by
  have z (i : Int) (s : i<site n+4) : x i=bit (47+(i-site n)) := by
    rw [h.1 _ (by unfold gate remote site at *;omega)]
    exact same (by unfold gate remote site;omega)
  constructor
  · exact fun i hi => z i (by omega)
  rw [word,z _ (by omega),word,z _ (by omega),word,z _ (by omega),word,z _ (by omega),word,
    show 47+(site n-site n)=(47:Int) by omega,
    show 47+(site n+1-site n)=(48:Int) by omega,
    show 47+(site n+1+1-site n)=(49:Int) by omega,
    show 47+(site n+1+1+1-site n)=(50:Int) by omega]
  decide

theorem Socket.wait {r : Nat} (h : Socket x (remote n r))
    (b : x (terminal (remote n r))=false) :
    firstLow x (site n) (21+26*r) := by
  obtain ⟨k,u,z⟩ := (h.armed.time _).mp (h.sent b)
  rw [show 21+26*r=k by unfold remote flightTime at z;omega]
  exact u

theorem Socket.idle {r : Nat} (h : Socket x (remote n r))
    (b : x (terminal (remote n r))=true) (k : Nat) : ¬low x (site n) k :=
  fun z => h.silent b (h.armed.heard.mpr ⟨k,z⟩)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare
