import Rule30.WatchHead

/-!
Positive displacement permits a closed moving read head. One
successful iteration supplies fixed periodic backgrounds for the
entire family of admitted payloads.
-/
namespace Rule30.Watched.Control.Motion.Head.Block

open FeedRail
open Fifteen.Relay.Cycle (Same)
open Diagonal.Packets.Spatial

def stacks (m : Block) : Nat → Rail
  | 0 => fun _ => false
  | n+1 => m.route (stacks m n)

def loop (m : Block) : Rail := fun i => m.stacks (i+1) i
def source (m : Block) (x : Nat) := build m.loop x
def margin (m : Block) := m.steps+m.span

variable {m : Block} {x : Nat}

theorem stable (pos : 0<m.span) (k l : Nat) (e : k≤l) : Same (m.stacks k) (m.stacks l) k := by
  induction k generalizing l with
  | zero => intro i hi;omega
  | succ k ih =>
    obtain ⟨l,rfl⟩ : ∃ j,l=j+1 := ⟨l-1,by omega⟩
    exact fun i hi => m.extend (ih l (by omega)) i (by omega)

theorem early (pos : 0<m.span) (k : Nat) : Same (m.stacks k) m.loop k := by
  intro i hi
  exact (stable pos (i+1) k hi i (by omega)).symm

theorem close (pos : 0<m.span) : m.route m.loop=m.loop := by
  funext i
  exact (m.extend (early pos i) i (by omega)).symm

theorem restore (pos : 0<m.span) (h : m.good x) :
    Vault.frame (m.source x) m.steps m.span=m.source (m.update x) := by
  have v := m.done h m.loop
  rw [close pos] at v
  exact v

theorem tails (pos : 0<m.span) (h : m.good x) :
    ∃ a p : Nat, 0<p ∧ a+p≤m.margin+2^(2*m.steps) ∧
    ∀ j≥a,m.loop (j+p)=m.loop j := by
  have d : Determined (m.source x) (-↑m.margin) (2*m.steps) := by
    apply determines (s:=0) (d:=m.margin) (t:=m.steps)
      (by unfold margin;omega) (by have := m.pace;unfold margin;omega)
    intro i le
    have g := congrFun (restore pos h) (i+↑m.margin)
    rw [Vault.frame,shift,show i+↑m.margin-↑m.span=i+↑m.steps by unfold margin;omega] at g
    rw [Diagonal.Packets.Ground.right,g,Diagonal.Packets.Ground.right,run,
      Int.natCast_zero,Int.add_zero,source,source,build,build,if_pos (by omega),if_pos (by omega)]
  obtain ⟨a,p,u,v,f⟩ := d.repeats
  refine ⟨m.margin+a,p,u,by omega,?_⟩
  intro j hj
  have k := f (-↑j) (by omega)
  rw [show -↑j-↑p = -↑(j+p) by omega,source,Control.left,Control.left] at k
  exact k

def background (m : Block) (a p : Nat) (pos : 0<p) : Period :=
  ⟨List.ofFn fun i : Fin p => m.loop (a+i.val), by rw [List.length_ofFn];omega⟩

def code (m : Block) (a p : Nat) (pos : 0<p) (x : Code Nat) : Encoding where
  left := background m a p pos
  right := ⟨[false],by decide⟩
  start _ := 1-↑a
  data w := List.ofFn fun i : Fin (a+(x w).log2+1) => m.source (x w) (1-↑a+↑i.val)

theorem read {a p : Nat} {pos : 0<p} (period : ∀ j≥a,m.loop (j+p)=m.loop j) (i : Nat) :
    (m.background a p pos).read i=m.loop (a+i) := by
  simp only [background,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<p
    · rw [Nat.mod_eq_of_lt h]
    have e : i%p=(i-p)%p := Nat.mod_eq_sub_mod (by omega)
    rw [e,ih (i-p) (by omega),←period (a+(i-p)) (by omega),show a+(i-p)+p=a+i by omega]

theorem fixed (pos : 0<m.span) (h : m.good x) :
    ∃ a p : Nat, ∃ gt : 0<p, a+p≤m.margin+2^(2*m.steps) ∧
      ∀ (x : Code Nat) (w : List Bool), (m.code a p gt x).row w=m.source (x w) := by
  obtain ⟨a,p,u,l,e⟩ := tails pos h
  refine ⟨a,p,u,l,?_⟩
  intro x w
  funext i
  rw [Encoding.row]
  dsimp only [code]
  by_cases lt : i<1-↑a
  · rw [if_pos lt,read e,source,build,if_pos (by omega),
      show a+(1-↑a-i-1).toNat=(-i).toNat by omega]
  rw [if_neg lt]
  simp only [List.length_ofFn]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show 1-↑a+↑(i-(1-↑a)).toNat=i by omega]
  rename_i b
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [source,Control.right,short _ _ (by omega)]
  simp [Period.read]

def payload (m : Block) (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => m.update (payload m x k)

theorem repeats (pos : 0<m.span) (h : ∀ k,m.good (m.payload x k)) (k : Nat) :
    Vault.frame (m.source x) (k*m.steps) (k*m.span)=m.source (m.payload x k) := by
  induction k with
  | zero => rw [Nat.zero_mul,Nat.zero_mul,Vault.reset,payload]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,←Vault.frames,ih,payload]
    exact restore pos (h k)

end Rule30.Watched.Control.Motion.Head.Block
