import Rule30.DoubleRelayBobbinTrackLatchEdgeProduction

/-! Append a nonempty train of complete banks to the production.
Its length preserves the stride. Its final bank supplies a known
high on each live sweep, independent of the data and train length. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

variable {l : Lane} {v y : List (Sym α)}

def train (k : Nat) := (List.replicate k true).flatMap (emit (tag a c))
def frameWord (u : Word) (v : List (Sym α)) (k : Nat) :=
  core a c (tag a c) u v ++ train a c (k+1)

theorem train_front (k : Nat) :
    train a c (k+1)=tag a c ++ train a c k := by
  rw [train,List.replicate_succ,List.flatMap_cons,emit,if_pos rfl,train]

theorem train_back (k : Nat) :
    train a c (k+1)=train a c k ++ tag a c := by
  induction k with
  | zero =>
    rw [train_front]
    simp only [train,List.replicate_zero,List.flatMap_nil,List.append_nil,List.nil_append]
  | succ k ih =>
    rw [train_front,ih,←List.append_assoc,←train_front,←ih]

theorem train_dvd (l : Lane) (k : Nat) :
    l.stride (enlarge a).B∣(train a c k).length := by
  induction k with
  | zero => exact Nat.dvd_zero _
  | succ k ih =>
    rw [train_front,List.length_append]
    exact Nat.dvd_add (tag_dvd a c l) ih

theorem end_frame (u : Word) (k : Nat) (i : inlet l) (r : Trace c ((enlarge a).extra c) l v y) :
    (l.offset (enlarge a).B+l.stride (enlarge a).B-
      (frameWord a c u v k).length%l.stride (enlarge a).B)%l.stride (enlarge a).B=
      l.stride (enlarge a).B/4 := by
  rw [frameWord,List.length_append,Nat.add_mod,Nat.mod_eq_zero_of_dvd (train_dvd a c l _),
    Nat.add_zero,Nat.mod_mod,end_core a c u i r]

theorem long (u : Word) (v : List (Sym α)) (k : Nat) (l : Lane) (i : inlet l) :
    2*l.stride (enlarge a).B≤(frameWord a c u v k).length := by
  rw [frameWord,List.length_append,core_length a c u l i]
  exact Nat.le_trans (framed_length a c u v l) (Nat.le_add_right _ _)

theorem final_bit (u : Word) (v : List (Sym α)) (k : Nat)
    (h : (tag a c)[(tag a c).length-l.stride (enlarge a).B/4]?=some true) :
    let t := frameWord a c u v k
    t[t.length-l.stride (enlarge a).B/4]?=some true := by
  have p : l.stride (enlarge a).B≤(tag a c).length :=
    Nat.le_of_dvd (by rw [tag_length];exact (enlarge a).size_pos c) (tag_dvd a c l)
  dsimp only [frameWord]
  rw [train_back,←List.append_assoc,List.length_append,List.getElem?_append_right (by omega)]
  rw [show ∀m : Nat,m+(tag a c).length-l.stride (enlarge a).B/4-m=
    (tag a c).length-l.stride (enlarge a).B/4 from fun _ => by omega,h]

theorem train_read (k : Nat)
    (f : pick (l.stride (enlarge a).B) (l.stride (enlarge a).B/4) (tag a c)=
      List.replicate ((enlarge a).room c l) (live l)) :
    pick (l.stride (enlarge a).B) (l.stride (enlarge a).B/4) (train a c k)=
      List.replicate (k*(enlarge a).room c l) (live l) := by
  have p := l.positive (enlarge a).base
  have d : l.stride (enlarge a).B/4<l.stride (enlarge a).B := by omega
  induction k with
  | zero =>
    rw [Nat.zero_mul,List.replicate_zero,←List.length_eq_zero_iff,pick_length]
    apply Nat.div_eq_of_lt
    rw [show (train a c 0).length=0 from rfl];omega
  | succ k ih =>
    rw [train_front,pick_append p d,Nat.mod_eq_zero_of_dvd (tag_dvd a c l),
      Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt d,ih,f,Nat.succ_mul,
      Nat.add_comm (k*_),List.replicate_append_replicate]

theorem read_frame (u : Word) (k : Nat) (i : inlet l) (r : Trace c ((enlarge a).extra c) l v y)
    (f : pick (l.stride (enlarge a).B) (l.stride (enlarge a).B/4) (tag a c)=
      List.replicate ((enlarge a).room c l) (live l)) :
    view a l (frameWord a c u v k)=view a l (core a c (tag a c) u v) ++
      List.replicate ((k+1)*(enlarge a).room c l) (live l) := by
  rw [view,frameWord,pick_append (l.positive (enlarge a).base) (l.bound (enlarge a).base),
    end_core a c u i r,train_read a c _ f]

theorem halted (u : Word) (i : inlet l) (e : live l=false)
    (r : Trace c ((enlarge a).extra c) l v y) :
    ∃n,view a l (core a c (tag a c) u v)=Z n := by
  obtain ⟨k,h⟩ := panel_erase a c u i e
  obtain ⟨n,g⟩ := body_erase a c r e
  rw [core_view a c u i r,framed,view_append a _ _ (panel_dvd a c l u),h,g,←Z_add]
  exact ⟨_,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
