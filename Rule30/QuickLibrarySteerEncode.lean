import Rule30.QuickLibrarySteerGrowth
import Rule30.WatchedEncoding

/-!
A literal finite input and a constant thirty-cell head between two
fixed periodic tails. Neither the encoding nor the stationary
comparison depends on the duration of a computation.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor
open Watched (pack pack_bit)

def header := List.ofFn fun k : Fin 30 => cruise.testBit k.val

def code : Encoding where
  left := ⟨List.ofFn (fun k : Fin 137 => base (-1-↑k.val)),by rw [List.length_ofFn]; decide⟩
  right := ⟨[false],by decide⟩
  start _ := 19
  data u := header ++ u

private theorem read_left (i : Int) (hi : i<19) :
    code.left.read (19-i-1).toNat=wall 19 i := by
  simp only [code,Period.read,List.get_eq_getElem,List.getElem_ofFn,
    List.length_ofFn,wall,base]
  congr 2
  omega

private theorem read_right (u : List Bool) (k : Nat) :
    code.row u (19+↑k)=(header++u)[k]?.getD false := by
  rw [Encoding.row,if_neg (show ¬19+↑k<code.start u by change ¬19+↑k<(19:Int); omega)]
  change (if h : (19+↑k-(19:Int)).toNat<(header++u).length then
      (header++u).get ⟨_,h⟩
    else code.right.read ((19+↑k-(19:Int)).toNat-(header++u).length))=_
  rw [show (19+↑k-(19:Int)).toNat=k by omega]
  by_cases h : k<(header++u).length
  · rw [dif_pos h,List.getElem?_eq_getElem h]; rfl
  rw [dif_neg h,List.getElem?_eq_none (by omega)]
  change (⟨[false],by decide⟩ : Period).read (k-(header++u).length)=false
  simp [Period.read]

theorem encoded (u : List Bool) : Ready (code.row u) 19 (pack u) := by
  have len : header.length=30 := by simp only [header,List.length_ofFn]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [Encoding.row,if_pos (show i<code.start u from hi)]
    exact read_left i hi
  · intro k hk
    rw [read_right,List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
    simp only [header,List.getElem_ofFn,Option.getD_some]
  intro k
  rw [show (19:Int)+30+↑k=19+↑(30+k:Nat) by omega,read_right,pack_bit,
    List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]

theorem literal (u : List Bool) (k : Nat) :
    code.row u (49+↑k)=u[k]?.getD false := by
  rw [←pack_bit]
  exact (encoded u).data k

theorem encoded_iff (u : List Bool) :
    detects (code.row u) ↔ Halts advance done (pack u) :=
  (correct (encoded u) (by decide)).symm

theorem physical (u : List Bool) {n : Nat} (l : live (pack u) n) :
    run (code.row u) (11*n)=seed (19+↑n) (word (pack u) n) ∧
      run (code.row u) (11*n+11) (46+↑n)=trigger (word (pack u) n) ∧
      ∀ t<11*n, ¬ reports (run (code.row u) t) := by
  obtain ⟨h,q⟩ := (encoded u).passes (by decide) l
  rw [run_add,show (46:Int)+↑n=19+↑n+27 by omega]
  exact ⟨h.whole,h.decision,q⟩

/-- With a terminating one the edge is exactly determined, even during
the pass that makes the return decision. -/
theorem edge (u : List Bool) {n : Nat} (l : live (pack (u++[true])) n) :
    let x := run (code.row (u++[true])) (11*n+11)
    let j := (50:Int)+↑n
    x (j+↑(u.length+10*(n+1)))=true ∧
      ∀ m>u.length+10*(n+1), x (j+↑m)=false := by
  have h := ((encoded _).passes (by decide) l).1.grows
  have last := growth (grows (Watched.terminated u) n)
  rw [←run_add,show (19:Int)+↑n+1+30=50+↑n by omega] at h
  rw [show u.length+10*(n+1)=u.length+10*n+10 by omega]
  exact ⟨(h _).trans last.1,fun _ le => (h _).trans (last.2 _ le)⟩

end Rule30.Quick.Seven.Library.Steer.Motor
