import Rule30.CompassQueueFlareMillPacket
import Rule30.CompassQueueFlareCutLock
import Rule30.CompassQueueFlareHeartbeat

/-!
A literal bit in each of n+1 equal periods. The same original
word length gives the same finite patch extent and two periodic
tails. The full range of operand sites is protected indefinitely
when every payload is zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
open Center.Reverse (word)
open Bell.Crest.Scan.Relay (anchor field)
set_option Elab.async false

def base (k : Nat) : Int := 9+286*↑k
def point (k : Nat) : Int := base k+12
def slot (n i : Nat) := point (last n i)
def port (n r : Nat) := point (last n 0-(r+1))
def firstCell (n : Nat) := base (last n 0)
def bound (n : Nat) := gate (9+22*last n n)
def width (w : Word) := (w.length-9)/5
def number (n : Nat) (j : Int) := (j-slot n 0).toNat/286

def idle (n : Nat) : Row := fun j =>
  if j<bound n then bit (38+j)
  else if j<bound n+8 then (176:Nat).testBit (j-bound n).toNat else false

def image (n : Nat) (w : Word) : Row := fun j =>
  let i := number n j
  if i≤n ∧ j=slot n i then (w[index i]?).getD false else idle n j

def west : Period where
  bits := List.ofFn fun i : Fin 143 => bit (46-↑i.val)
  positive := by rw [List.length_ofFn];decide

def code : Encoding where
  left := west
  right := ⟨[false],by decide⟩
  start w := firstCell (width w)
  data w :=
    let n := width w
    List.ofFn fun i : Fin (bound n+8-firstCell n).toNat => image n w (firstCell n+↑i.val)

def board (n i : Nat) := code.row (input n i)
def wait (n r : Nat) := run (idle n) (572*r)
def trigger (n i r : Nat) := Copy.flip (wait n r) (slot n i)

variable {n i j r : Nat} {a : Int}

theorem anchorEq (k : Nat) : base k=anchor (2*k) := by unfold base anchor site;omega

theorem numbering (n i : Nat) : number n (slot n i)=i := by
  unfold number slot point base last;omega

theorem covered (h : i≤n) : firstCell n≤slot n i ∧ base (last n i)+32<bound n := by
  unfold firstCell slot point base last bound gate last;omega

theorem widthAt (n i : Nat) : width (input n i)=n := by rw [width,length];omega

theorem extent (n i : Nat) :
    code.left.bits.length=143 ∧ code.right.bits.length=1 ∧
    code.start (input n i)=9+286*↑(3*n+7:Nat) ∧ (code.data (input n i)).length=122+286*n := by
  simp only [code,west,List.length_ofFn,widthAt]
  refine ⟨trivial,rfl,rfl,?_⟩
  unfold bound gate firstCell base last;omega

theorem encoded (w : Word) : code.row w=image (width w) w := by
  let n := width w
  funext j
  rw [Encoding.row]
  change (if j<firstCell n then west.read _ else _) = image n w j
  have a : firstCell n<bound n := by unfold firstCell bound base gate last;omega
  split
  · rename_i b
    have e : ¬(number n j≤n ∧ j=slot n (number n j)) := by
      rintro ⟨u,v⟩;have := covered u;omega
    simp only [image,if_neg e,idle,if_pos (show j<bound n by omega),west,Period.read,
      List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    exact same (by dsimp only [code];unfold firstCell base n at *;omega)
  dsimp only [code]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show firstCell (width w)+↑(j-firstCell (width w)).toNat=j by unfold n at *;omega]
  rename_i e
  rw [List.length_ofFn] at e
  have c : bound n+8≤j := by unfold n at *;omega
  have b : ¬(number n j≤n ∧ j=slot n (number n j)) := by
    rintro ⟨u,v⟩;have := (covered u).2;unfold slot point at v;omega
  simp [image,b,idle,show ¬j<bound n by omega,show ¬j<bound n+8 by omega,Period.read]

theorem row (n i : Nat) : board n i=image n (input n i) := by rw [board,encoded,widthAt]

theorem inputBit (h : i≤n+1) (l : j≤n) :
    board n i (slot n j)=decide (i=j) := by
  rw [row,image,numbering,if_pos ⟨l,rfl⟩,select _ _ h l];rfl

theorem fixed (_h : i≤n) : bit (38+slot n i)=false := by
  rw [same (j:=59) (by unfold slot point base;omega)];decide

theorem neutral (n : Nat) : board n (n+1)=idle n := by
  funext j
  by_cases u : number n j≤n ∧ j=slot n (number n j)
  · let i := number n j
    have l : i≤n := u.1
    have b : slot n i<bound n := by have := covered l;unfold slot point;omega
    rw [show j=slot n i from u.2,inputBit (Nat.le_refl _) l,decide_eq_false (by omega),
      idle,if_pos b,fixed l]
  rw [row,image,if_neg u]

theorem one (h : i≤n) : board n i=Copy.flip (board n (n+1)) (slot n i) := by
  funext j
  rw [Copy.flip]
  split
  · subst j
    rw [inputBit (by omega) h,inputBit (by omega) h,decide_eq_true rfl,decide_eq_false (by omega)]
    rfl
  rename_i b
  by_cases u : number n j≤n ∧ j=slot n (number n j)
  · let k := number n j
    have l : k≤n := u.1
    have v : j=slot n k := u.2
    rw [v,inputBit (by omega) l,inputBit (by omega) l,decide_eq_false (by
      intro q;rw [q] at b;contradiction),decide_eq_false (by omega)]
  rw [row,row,image,image,if_neg u,if_neg u]

theorem atZero (h : i≤n) : board n i=trigger n i 0 := by rw [one h,neutral];rfl

theorem shield (n : Nat) :
    Socket (idle n) (9+22*last n n) ∧ idle n (terminal (9+22*last n n))=true := by
  have e : ∀ j : Nat,j<8 → idle n (bound n+↑j)=(176:Nat).testBit j := by
    intro j l
    rw [idle,if_neg (by omega),if_pos (by omega),show (bound n+↑j-bound n).toNat=j by omega]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j l
    rw [idle,if_pos (show j<bound n from l)]
    exact same (by unfold gate;omega)
  · change word (idle n) (bound n) 7=48
    have p : Packet.Has (idle n) (bound n) 7 176 :=
      fun i l => (e i (by omega)).symm
    rw [Cut.packedWord p]
  exact (e 7 (by decide)).trans (by decide)

theorem background (n t : Nat) (l : a<bound n) :
    run (idle n) t a=bit (38+a+39*↑t) := by
  obtain ⟨q,p⟩ := shield n
  rw [(q.protected p t).1 a l]
  exact same (by unfold gate;omega)

theorem stable (n r : Nat) (l : a<bound n) : wait n r a=bit (38+a) := by
  rw [wait,background _ _ l]
  exact same (by omega)

theorem low (r : Nat) (h : i≤n) : wait n r (slot n i)=false := by
  rw [stable _ _ (by have := covered h;unfold slot point;omega),fixed h]

theorem switched (n i r : Nat) (a : Int) : trigger n i r a≠wait n r a ↔ a=slot n i := by
  rw [trigger,Copy.flip];split <;> simp_all

theorem high (r : Nat) (h : i≤n) : trigger n i r (slot n i)=true := by
  rw [trigger,Copy.flip,if_pos rfl,low r h];rfl

theorem ready (r : Nat) (h : i≤n) :
    Cut.Wide (trigger n i r) (base (last n i)) true true := by
  intro a l
  rw [trigger,Copy.flip,stable _ _ (by have := covered h;omega),field]
  by_cases b : a=slot n i
  · rw [if_pos b,if_pos (by unfold slot point at b;omega),b,fixed h];rfl
  rw [if_neg b,if_neg (by unfold slot point at b;omega)]
  split
  · rename_i e
    rw [same (j:=60) (by unfold base at *;omega)]
    decide
  exact same (by unfold base;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
