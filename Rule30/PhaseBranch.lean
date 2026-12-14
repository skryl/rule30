import Rule30.PhaseArithmetic

/-!
For a nonnegative signed sum the exit has either the zero trit at the
cut or a positive trit already travelling on its left. The longer the
computation, the shorter the remaining wire. An arbitrary continuation
therefore receives the correct trit at a fixed time and position.
-/
namespace Rule30.Ruler.Memory
open Packet
open Weighted (Q Op pad code Tape Ready initial cells)
open ZeroTest (base)

private theorem tile {x : Row} {a : Int} (align : a%20=0)
    (g : ∀ j, a ≤ j → j < a+20 → x j = background j) :
    Has x a 20 (code pad) := by
  intro i hi
  rw [g _ (by omega) (by omega),background,show ((a+↑i)%20).toNat=i by omega]

private theorem survive {x : Row} {a : Int} {v : List Op} (h : Tape x a v)
    (align : a%20=0) (n : Nat) (g : ∀ j, a ≤ j → j < a+40*↑n → x j = background j) :
    Tape (frame x (12*n)) a v := by
  induction n generalizing x with
  | zero => simpa [origin]
  | succ n ih =>
    have b : Tape x (a+40) (pad::pad::v) := by
      rw [Tape,Tape,show Weighted.width pad=20 by rfl,
        show a+40-↑(20:Nat)=a+20 by omega,show a+20-↑(20:Nat)=a by omega]
      exact ⟨tile (by omega) (fun i lo hi => g i (by omega) (by omega)),
        tile align (fun i lo hi => g i lo (by omega)),h⟩
    have kept : Tape (frame x 12) a v := by
      have s := b.safe.1
      have moved := h.shift (y:=frame x 12) 0 (by
        intro i hi
        rw [Int.add_zero]
        exact s i (by omega))
      rwa [Int.add_zero] at moved
    rw [show 12*(n+1) = 12+12*n by omega,add]
    apply ih kept
    intro j lo hi
    have eq : frame x 12 j = frame background 12 j :=
      light_cone (fun i l u => g i (by omega) (by omega))
    exact eq.trans (congrFun (steady 1) j)

private theorem add_pads {x : Row} {a : Int} {v : List Op} (h : Tape x a v)
    (align : a%20=0) (n : Nat) (g : ∀ j, a ≤ j → j < a+20*↑n → x j = background j) :
    Tape x (a+20*↑n) (List.replicate n pad++v) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,Tape,show Weighted.width pad=20 by rfl,
      show a+20*↑(n+1)-↑(20:Nat)=a+20*↑n by omega]
    exact ⟨tile (by omega) (fun i l u => g i (by omega) (by omega)),
      ih (fun i l u => g i l (by omega))⟩

private theorem run_pads {x : Row} {a : Int} {v : List Op} {q : Q} (n : Nat)
    (h : Ready x a q (List.replicate n pad++v)) :
    Ready (run x (12*n)) (a+↑(12*n)-20*↑n) q v := by
  induction n generalizing x a with
  | zero => simpa [run] using h
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append] at h
    have p := h.next
    rw [show Weighted.units pad q=1 by rfl,show Weighted.act pad q=q by rfl,
      show Weighted.width pad=20 by rfl] at p
    have d := ih p
    rw [← run_add,show 12*1+12*n=12*(n+1) by omega,
      show a+↑(12*1:Nat)-↑(20:Nat)+↑(12*n)-20*↑n=a+↑(12*(n+1))-20*↑(n+1) by omega] at d
    exact d

theorem raw {x : Row} {t : Nat} {a : Int} {v : List Op} {q : Q}
    (h : Ready (frame x t) a q v) : Ready (run x t) (a+↑t) q v := by
  refine ⟨h.tape.shift _ (fun _ _ => rfl),?_⟩
  intro i hi
  rw [h.reg i hi,frame,show a+↑t+↑i=a+↑i+↑t by omega]

theorem trit {x : Row} {r : Nat} (value : Holds x r)
    (exit : Has x 0 27 (Exit.path false 0)) :
    Has x (-640*↑r) 16 (Packet.trit.state (ZeroTest.bit r)) ∧
    ∀ j < -640*(r:Int), x j = background j := by
  constructor
  · by_cases z : r=0
    · subst r
      rw [Int.natCast_zero,Int.mul_zero]
      exact exit.replace (by decide) (by decide +kernel)
    intro i hi
    rw [value _ (by omega),ZeroTest.bit,if_neg (by omega)]
    exact (marker r).1 _ hi
  · intro j hj
    exact (value _ (by omega)).trans ((marker r).2 _ hj)

theorem route {x : Row} {D r : Nat} {v : List Op} (t : Nat)
    (rD : r ≤ D) (h : Tape (frame x t) (-640*↑D) v)
    (right : ∀ j ≥ -640*(D:Int), frame x t j = phase r j ∨ 0 ≤ j)
    (exit : Has (frame x t) 0 27 (Exit.path false 0)) :
    Ready (run x (t+384*(D-r))) (↑(t+384*(D-r))-640*↑D) (ZeroTest.bit r) v := by
  let y : Row := fun j => if j < -640*(D:Int) then phase r j else frame x t j
  have p : Holds y r := by
    intro j hj
    unfold y
    split
    · rfl
    · exact (right j (by omega)).resolve_right (by omega)
  have z : Has y 0 27 (Exit.path false 0) := by
    intro i hi
    rw [show y (0+↑i)=frame x t (0+↑i) from if_neg (by omega)]
    exact exit i hi
  obtain ⟨reg,bg⟩ := trit p z
  have ready : Ready (frame x t) (-640*↑r) (ZeroTest.bit r)
      (List.replicate (32*(D-r)) pad ++ v) := by
    constructor
    · have a := add_pads h (by omega) (32*(D-r)) (by
        intro j lo hi
        have b := bg j (by omega)
        rwa [show y j=frame x t j from if_neg (by omega)] at b)
      rwa [show (-640:Int)*↑D+20*↑(32*(D-r)) = -640*↑r by omega] at a
    · intro i hi
      have q := reg i hi
      rwa [show y (-640*↑r+↑i)=frame x t (-640*↑r+↑i) from if_neg (by omega)] at q
  have out := run_pads _ (raw ready)
  rw [← run_add,show 12*(32*(D-r))=384*(D-r) by omega,
    show (-640:Int)*↑r+↑t+↑(384*(D-r))-20*↑(32*(D-r))=↑(t+384*(D-r))-640*↑D by omega] at out
  exact out

theorem time_bound {u : List Op} {n : Nat} {h : Int} (e : Square.Effect u 1 1 n h) :
    h ≤ (n:Int) := by
  have bound (p : List Op) (r : Q) : Square.duration p r ≤ 228*p.length := by
    induction p generalizing r with
    | nil => exact Nat.le_refl 0
    | cons c p ih =>
      have one : Weighted.units c r ≤ 19 := by
        exact (show ∀ c r, Weighted.units c r ≤ 19 by decide) _ _
      have := ih (Weighted.act c r)
      rw [Square.duration,List.length_cons]
      omega
  have b := bound u 1
  rw [e.length] at b
  have := e.time
  omega

def distance (m : Int) (n : Nat) := 14*m.natAbs+276*n+16
def edge (m : Int) (n : Nat) : Int := -640*↑(distance m n)
def arrival (m : Int) (n : Nat) := 384*((base n:Int)+↑(distance m n)-m).toNat

def branch (m : Int) (u v : List Op) : Row := fun j =>
  if j < edge m u.length then initial (edge m u.length) 1 v j else encode m u j

variable {u : List Op} {n : Nat} {h : Int}

theorem tails (m : Int) (e : Square.Effect u 1 1 n h) (v : List Op) :
    let s := edge m n - ↑(cells v)
    (∀ j < s, branch m u v j = background (j-s)) ∧
    (∀ j ≥ (689:Int)+10432*↑n, branch m u v j = false) := by
  constructor
  · intro j hj
    rw [branch,e.length,if_pos (by omega),(Weighted.tails _ _ _).1 j hj,background]
    congr 1
    omega
  · intro j hj
    rw [branch,e.length,if_neg (by unfold edge; omega)]
    exact (exterior m e).2 j hj

theorem receives (m : Int) (e : Square.Effect u 1 1 n h) (pos : 0 ≤ m+h)
    (v : List Op) :
    let t := arrival m n
    Ready (run (branch m u v) t) (↑t+edge m n) (ZeroTest.bit (m+h)) v := by
  let D := distance m n
  let d := count n h
  let r := (m+h).toNat
  have len := e.length
  have hh := time_bound e
  have hd : (d:Int)=↑(base n)+h := (timing e).2.2
  have rD : r ≤ D := by unfold D distance r;omega
  have vr : (r:Int) = m+h := by unfold r;omega
  have large : edge m n+40*↑(32*d) ≤ (-8448:Int)*↑(offset m n).natAbs := by
    unfold edge distance offset
    unfold base at hd ⊢
    omega
  have same_right (j : Int) (hj : edge m n ≤ j) : branch m u v j = encode m u j := by
    rw [branch,len,if_neg (by omega)]
  have tape : Tape (branch m u v) (edge m n) v := by
    have t := (Weighted.initialized (edge m n) 1 v).tape.shift (y:=branch m u v) 0
      (fun j hj => by rw [branch,len,Int.add_zero,if_pos hj])
    rwa [Int.add_zero] at t
  have kept := survive tape (by unfold edge;omega) (32*d) (by
    intro j lo hi
    rw [same_right j lo]
    exact (exterior m e).1 j (by omega))
  rw [show 12*(32*d)=384*d by omega] at kept
  obtain ⟨p,q⟩ := result m e
  have ok : Ready (run (branch m u v) (384*d+384*(D-r)))
      (↑(384*d+384*(D-r))-640*↑D) (ZeroTest.bit r) v := by
    apply route _ rD kept
    · intro j hj
      by_cases neg : j < 0
      · left
        rw [same same_right _ _ hj,vr]
        exact p j neg
      exact .inr (by omega)
    · intro i hi
      rw [same same_right _ _ (by unfold edge;omega)]
      exact q i hi
  rw [show 384*d+384*(D-r)=arrival m n by unfold arrival D;omega,vr] at ok
  exact ok

theorem execute (m : Int) (e : Square.Effect u 1 1 n h) (pos : 0 ≤ m+h)
    (v : List Op) :
    let q := ZeroTest.bit (m+h)
    let t := arrival m n+Square.duration v q
    Ready (run (branch m u v) t) (↑t+edge m n-↑(cells v)) (Square.finish v q) [] := by
  have p := Square.execute _ _ (receives m e pos v)
  rw [← run_add,show (↑(arrival m n):Int)+edge m n+
      ↑(Square.duration v (ZeroTest.bit (m+h)))=
      ↑(arrival m n+Square.duration v (ZeroTest.bit (m+h)))+edge m n by omega] at p
  exact p

end Rule30.Ruler.Memory
