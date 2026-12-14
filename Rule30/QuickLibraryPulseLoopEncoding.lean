import Rule30.QuickLibraryPulseLoopSelect
import Rule30.WatchedEncoding

/-!
Every eventually periodic command script works with fixed tails.
Memory words have a trailing one to retain their length.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Loop
open Watched (pack pack_bit)

def Cyclic (p : Script) (i m : Nat) := ∀ k≥i, p (k+m)=p k

theorem Cyclic.tape (h : Cyclic p i m) : Loop.tape p (i+m)=Loop.tape p i := by
  have same (n k : Nat) (le : i≤k) : build p (k+m) n=build p k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih => rw [build,build,h k le,show k+m+1=k+1+m by omega,ih _ (by omega)]
  funext j
  exact congrFun (same _ _ (Nat.le_refl i)) j

open Diagonal.Packets.Spatial

/-- The period is a property of the program alone. -/
theorem Cyclic.exterior (h : Cyclic p i m) (pos : 0<m) :
    ∃ a b : Nat, 0<b ∧ a+b≤52*(i+m)+2^(104*(i+m)) ∧
      ∀ j≥a, Loop.tape p 0 (j+b)=Loop.tape p 0 j := by
  let x := start p (load false 0)
  have left : ∀ l : Int, l ≤ -↑(52*(i+m):Nat)-1 →
      Diagonal.Packets.Ground.right x (52*(i+m)) l =
      Diagonal.Packets.Ground.right x (52*i) (l+↑(52*m:Nat)) := by
    intro l hl
    unfold Diagonal.Packets.Ground.right x
    rw [orbit p (loaded false 0),orbit p (loaded false 0),h.tape,seed,seed,if_pos (by omega),if_pos (by omega),
      show l+↑(52*m:Nat)+↑(52*i:Nat)=l+↑(52*(i+m):Nat) by omega]
  have d := determines (by omega : 0<52*m) (by omega : 52*m+2*(52*i)≤2*(52*(i+m))) left
  obtain ⟨r,b,u,v,f⟩ := d.repeats
  refine ⟨52*(i+m)+r,b,u,by rw [show 104*(i+m)=2*(52*(i+m)) by omega];omega,?_⟩
  intro j hj
  have a := f (-1-↑j) (by omega)
  unfold x start at a
  rw [seed,seed,if_pos (by omega),if_pos (by omega),
    show ((-1:Int)-(-1-↑j-↑b)).toNat=j+b by omega,show ((-1:Int)-(-1-↑j)).toNat=j by omega] at a
  exact a

def patch (p : Script) (a : Nat) :=
  List.ofFn (fun i : Fin a => tape p 0 (a-1-i.val))

def code (p : Script) (a b : Nat) (pos : 0<b) : Encoding where
  left := ⟨List.ofFn (fun i : Fin b => tape p 0 (a+i.val)),by rw [List.length_ofFn];exact pos⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data u := patch p a ++ u

variable {p : Script} {a b : Nat}

private theorem cycle (pos : 0<b) (repeatable : ∀ j≥a,tape p 0 (j+b)=tape p 0 j)
    (k : Nat) : tape p 0 (a+(k%b))=tape p 0 (a+k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases lt : k<b
    · rw [Nat.mod_eq_of_lt lt]
    rw [Nat.mod_eq_sub_mod (by omega),ih (k-b) (by omega),
      ←repeatable (a+(k-b)) (by omega),show a+(k-b)+b=a+k by omega]

theorem encoded (pos : 0<b) (repeatable : ∀ j≥a,tape p 0 (j+b)=tape p 0 j)
    (u : List Bool) : (code p a b pos).row u=start p (pack u) := by
  funext i
  rw [Encoding.row,start,seed]
  by_cases lt : i< -(a:Int)
  · rw [if_pos (show i<(code p a b pos).start u from lt),if_pos (by omega)]
    simp only [code,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    rw [cycle pos repeatable,show a+(-↑a-i-1).toNat=(-1-i).toNat by omega]
  rw [if_neg (show ¬i<(code p a b pos).start u from lt)]
  have len : (patch p a).length=a := List.length_ofFn
  change (if h : (i- -↑a).toNat<(patch p a++u).length then
      (patch p a++u).get ⟨_,h⟩ else
      (code p a b pos).right.read ((i- -↑a).toNat-(patch p a++u).length))=_
  by_cases neg : i<0
  · have hk : (i- -↑a).toNat<(patch p a).length := by omega
    rw [if_pos neg,dif_pos (by rw [List.length_append];omega),List.get_eq_getElem,
      List.getElem_append_left hk]
    simp only [patch,List.getElem_ofFn,show a-1-(i- -↑a).toNat=(-1-i).toNat by omega]
  rw [if_neg neg,pack_bit]
  by_cases small : i.toNat<u.length
  · rw [dif_pos (by rw [List.length_append];omega),List.get_eq_getElem,
      List.getElem_append_right (show (patch p a).length≤(i- -↑a).toNat by omega),List.getElem?_eq_getElem small]
    simp only [Option.getD_some]
    congr 1
    omega
  rw [dif_neg (by rw [List.length_append];omega),List.getElem?_eq_none (by omega)]
  simp [code,Period.read]

theorem Cyclic.encoding {i m : Nat} (h : Cyclic p i m) (pos : 0<m) :
    ∃ a b : Nat, ∃ hb : 0<b, a+b≤52*(i+m)+2^(104*(i+m)) ∧
      ∀ u, (code p a b hb).row u=start p (pack u) := by
  obtain ⟨a,b,l,t,e⟩ := h.exterior pos
  exact ⟨a,b,l,t,encoded l e⟩


def stock (b : Bool) := List.ofFn (fun i : Fin 10 => (tag b).testBit i.val)
def initial (b : Bool) (u : List Bool) := load b (pack (u++[true]))
def record (b : Bool) (u : List Bool) := stock b ++ (u++[true])

theorem pack_record (b : Bool) (u : List Bool) : pack (record b u)=initial b u := by
  apply Nat.eq_of_testBit_eq
  intro i
  have len : (stock b).length=10 := List.length_ofFn
  rw [pack_bit,record,initial]
  by_cases low : i<10
  · rw [load_low b _ low,List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
    simp only [stock,List.getElem_ofFn,Option.getD_some]
  obtain ⟨j,rfl⟩ : ∃ j, i=10+j := ⟨i-10,by omega⟩
  rw [load_high,pack_bit,List.getElem?_append_right (by omega),len,show 10+j-10=j by omega]

theorem top (b : Bool) (u : List Bool) : Watched.Top (initial b u) (10+u.length) := by
  constructor
  · rw [initial,load_high]
    exact (Watched.terminated u).1
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j, i=10+j := ⟨i-10,by omega⟩
  rw [initial,load_high]
  exact (Watched.terminated u).2 _ (by omega)

def attach (e : Encoding) (b : Bool) : Encoding where
  left := e.left
  right := e.right
  start u := e.start (record b u)
  data u := e.data (record b u)

theorem encoding {s : Script} {i m : Nat} (h : Cyclic s i m) (pos : 0<m) (b : Bool) :
    ∃ e : Encoding, ∀ u,
      e.row u=start s (initial b u) ∧
      (Halts (advance s) (done s) (0,initial b u) ↔ alarm.eventually (e.row u)) ∧
      ∀ k, Watched.Top (word s (initial b u) k) (10+u.length+52*k) := by
  obtain ⟨a,d,hd,_,ok⟩ := h.encoding pos
  refine ⟨attach (code s a d hd) b,fun u => ?_⟩
  have init : (attach (code s a d hd) b).row u=start s (initial b u) := by
    rw [←pack_record]
    exact ok (record b u)
  rw [init]
  exact ⟨rfl,correct s (loaded _ _),grows s (top b u)⟩

theorem scanner_encoding :
    ∃ e : Encoding, ∀ u,
      e.row u=start scanner (initial false u) ∧
      (Halts (advance scanner) (done scanner) (0,initial false u) ↔ alarm.eventually (e.row u)) ∧
      ∀ k, Watched.Top (word scanner (initial false u) k) (10+u.length+52*k) :=
  encoding (s:=scanner) (i:=0) (m:=1) (fun _ _ => rfl) (by decide) false

end Rule30.Quick.Seven.Library.Pulse.Loop
