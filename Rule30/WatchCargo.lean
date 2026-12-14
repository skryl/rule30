import Rule30.WatchTransit

/-!
Two leading crossings compute a chosen gate from two literal bits.
Further crossings carry this result to the left, in alternating
phase, for the remaining unbounded distance.
-/
namespace Rule30.Watched.Control.Twelve.Cargo

open Gates (Op result)

def layout (g : Op) : Nat :=
  match g.val with
  | 0 => 9 | 1 => 45 | 2 => 1085 | 3 => 2179
  | 4 => 15 | 5 => 7 | 6 => 221 | 7 => 191
  | 8 => 139 | 9 => 7307 | 10 => 61 | 11 => 1163
  | 12 => 1215 | 13 => 1095 | 14 => 195 | _ => 1

def load (g : Op) (a b : Bool) :=
  layout g ||| (a.toNat <<< 8) ||| (b.toNat <<< 9)

def present (x : Nat) (g : Op) (a b : Bool) := x%2^49=load g a b

private theorem table : ∀ g : Op, ∀ a b : Bool,
    let x := load g a b
    x<2^13 ∧ x.testBit 0=true ∧ x.testBit 8=a ∧ x.testBit 9=b ∧
      move (move x)%2^13=pattern (result g a b) := by decide +kernel

private theorem throughBlock {x y n : Nat} (e : Match x y n) :
    Match (block x) (block y) (12+n) := by
  intro i hi
  by_cases s : i<12
  · have a (z : Nat) : Match (block z) 1992 12 := Match.same (by unfold block;omega)
    exact (a x _ s).trans (a y _ s).symm
  obtain ⟨j,rfl⟩ : ∃j,i=12+j := ⟨i-12,by omega⟩
  have b (z : Nat) : (block z).testBit (12+j)=z.testBit j := by
    rw [←Nat.testBit_shiftRight]
    exact congrArg (fun u => Nat.testBit u j) (extract 1 z)
  rw [b,b,e _ (by omega)]

theorem move_match {x y n : Nat} (e : Match x y (n+18)) : Match (move x) (move y) n := by
  have t : Match (block x) (block y) (n+(plan (commands 10)).length) := by
    rw [time,show n+3*10=12+(n+18) by omega]
    exact throughBlock e
  exact (Store.Replay.transfer _ t).2

theorem encode (g : Op) (a b : Bool) (extra : Nat) :
    present (load g a b+2^49*extra) g a b := by
  have f := (table g a b).1
  unfold present
  omega

variable {x : Nat} {g : Op} {a b : Bool}

theorem odd (p : present x g a b) : x.testBit 0=true :=
  (Match.same (n:=49) p _ (by decide)).trans (table g a b).2.1

theorem inputs (p : present x g a b) (n : Nat) :
    seed (n+2) x (33+↑(12*n))=a ∧ seed (n+2) x (34+↑(12*n))=b := by
  obtain ⟨_,_,u,v,_⟩ := table g a b
  have e : Match x (load g a b) 49 := Match.same p
  rw [show (33:Int)+↑(12*n)=1+↑(12*(n+2)+8) by omega,
    show (34:Int)+↑(12*n)=1+↑(12*(n+2)+9) by omega]
  exact ⟨(read _ _ _).trans ((e _ (by decide)).trans u),
    (read _ _ _).trans ((e _ (by decide)).trans v)⟩

theorem computed (p : present x g a b) : Tag (move (move x)) (result g a b) :=
  (move_match (n:=13) (move_match (Match.same (n:=49) p))).clip.trans (table g a b).2.2.2.2

theorem delivered (p : present x g a b) (r k : Nat) :
    let s := seed (k+r+2) x
    let t := 60+30*r
    First s (30*(k+r+2)) ∧
      run s t (4+↑(12*k))=phase (result g (s (33+↑(12*(k+r)))) (s (34+↑(12*(k+r))))) r := by
  obtain ⟨u,v⟩ := inputs p (k+r)
  have e : run (seed (k+r+2) x) 60=seed (k+r) (move (move x)) := (transport (odd p) 2 _).eq
  dsimp only
  rw [u,v,run_add,e]
  exact ⟨report (odd p) _,(signal (computed p) r k).1⟩

end Rule30.Watched.Control.Twelve.Cargo
