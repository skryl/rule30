import Rule30.CompassBellCrestGlimpse

/-!
Two adjacent cells suffice at a lower position. The wall has a
missing pair at this residue, and the first four propagating
steps of a launch insert exactly that pair.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Glimpse
open Queue.Flare (Armed Base Band Valid bit back)
open Queue.Flare.Port (Ready Waiting Call request firstRequest)
open Center.Reverse (word short)

def edge (a : Int) : Detector := ⟨a-2,[false,true],by decide⟩
def Arrived (x : Row) (a : Int) := Starts (edge a).fires x

variable {x : Row} {a : Int} {n j t : Nat}

theorem edgeFires (a : Int) (x : Row) :
    (edge a).fires x ↔ x (a-2)=false ∧ x (a-1)=true := by
  rw [show a-1=a-2+1 by omega]
  constructor
  · intro h
    have l : x (a-2+0)=false := h ⟨0,by change 0<2;decide⟩
    rw [Int.add_zero] at l
    exact ⟨l,h ⟨1,by change 1<2;decide⟩⟩
  rintro ⟨b,c⟩ ⟨i,hi⟩
  change i<2 at hi
  match i with
  | 0 => change x (a-2+0)=false;rw [Int.add_zero,b]
  | 1 => exact c
  | _+2 => omega

private theorem wall : ∀ k : Fin 11,
    ¬(bit (45+39*↑k.val)=false ∧ bit (46+39*↑k.val)=true) := by
  decide +kernel

theorem shield (h : Armed x a) (l : t<11) : ¬(edge a).fires (run x t) := by
  have g := (h.prefix t (by omega)).1
  rw [edgeFires,g _ (by omega),g _ (by omega),
    show 47+39*↑t+(a-2-a)=45+39*↑t by omega,
    show 47+39*↑t+(a-1-a)=46+39*↑t by omega]
  exact wall ⟨t,l⟩

def mask : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 8
  | 3 => 256
  | _ => 1024

private theorem table : ∀ i : Fin 4,
    Valid (47+38*↑i.val) true 4 (mask i.val) (mask (i.val+1)) := by
  decide +kernel

theorem diagonal (b : Base x a 47) (q : word x a 4=0) (t : Nat) (l : t≤4) :
    Band (run x t) (a-↑t) (47+38*↑t) 4 (mask t) := by
  induction t with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero]
    exact ⟨b,by rw [run,q];decide⟩
  | succ t ih =>
    have v := (ih (by omega)).next (table ⟨t,by omega⟩)
    rw [show back true=1 from rfl,show a-↑t-1=a-↑(t+1:Nat) by omega,
      show (47:Int)+38*↑t+39-1=47+38*↑(t+1:Nat) by omega] at v
    exact v

def atEdge (t z i : Nat) :=
  if t+i<2 then bit (45+39*↑t+↑i) else z.testBit (t+i-2)

private theorem read {z : Nat} (b : Band x (a-↑t) (47+38*↑t) 4 (mask t))
    (r : z=word x (a-↑t) 4) (l : t≤4) (i : Nat) (g : i≤1) :
    x (a-2+↑i)=atEdge t z i := by
  rw [atEdge]
  split
  · rw [b.1 _ (by omega)]
    congr 1
    omega
  rw [r,Center.word_bit _ _ (by omega)]
  congr 1
  omega

private theorem arrival : ∀ k : Fin 5,∀ z : Fin 16,
    (mask k.val).testBit z.val=true →
      ((atEdge k.val z.val 0=false ∧ atEdge k.val z.val 1=true) ↔ k.val=4) := by
  decide +kernel

private theorem known (t z : Nat) (l : t≤4) (k : z<16) (m : (mask t).testBit z=true) :
    (atEdge t z 0=false ∧ atEdge t z 1=true) ↔ t=4 :=
  arrival ⟨t,by omega⟩ ⟨z,k⟩ m

private theorem phaseAt (x : Row) (a : Int) (t z : Nat) (l : t≤4)
    (g : Band x (a-↑t) (47+38*↑t) 4 (mask t)) (r : z=word x (a-↑t) 4) :
    (edge a).fires x ↔ t=4 := by
  have u := read g r l 0 (by decide)
  have v := read g r l 1 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at u
  rw [show a-2+↑(1:Nat)=a-1 by omega] at v
  rw [edgeFires,u,v]
  exact known t z l (by rw [r];exact short _ _ 4) (by rw [r];exact g.2)

theorem firstFour (b : Base x a 47) (q : word x a 4=0) (t : Nat) (l : t≤4) :
    (edge a).fires (run x t) ↔ t=4 :=
  phaseAt _ _ _ _ l (diagonal b q t l) rfl

theorem travel (h : Call x a) : Arrived x a 15 := by
  have p : Armed x a := Queue.Flare.Port.Good.armed (.inr h)
  have b : Base (run x 11) a 47 := (p.prefix 11 (by decide)).1.phase (by decide)
  constructor
  · rw [show 15=11+4 by decide,run_add,firstFour b h.launch _ (by decide)]
  intro t l
  by_cases g : t<11
  · exact shield p g
  rw [show t=11+(t-11) by omega,run_add,firstFour b h.launch _ (by omega)]
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Glimpse
