import Rule30.DoubleRelayBobbinWeaveCounterAlphabet
import Rule30.DoubleRelayBobbinWeaveCounterCompact
import Rule30.DoubleRelayBobbinTrackAlphabet

/-! A concrete track alphabet for every finite program. The compact
input can be exchanged as a list of bounded natural numbers, with
an executable inverse at each instruction boundary. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Counter
set_option Elab.async false
variable {n : Nat} {Q : Type}

def symbols (n : Nat) : Track.Alphabet (Cell (Fin n)) where
  n := 1280*n
  id c := (code id c).val
  bound c := (code id c).isLt
  inj x y h := injective (f:=id) (fun _ _ h => h) x y (Fin.ext h)
  all := letters n
  complete := letters_mem

def named (f : Q → Fin n) (inj : ∀x y,f x=f y → x=y)
    (qs : List Q) (cover : ∀q,q∈qs) : Track.Alphabet (Cell Q) where
  n := 1280*n
  id c := (code f c).val
  bound c := (code f c).isLt
  inj x y h := injective inj x y (Fin.ext h)
  all := alphabet f qs
  complete := complete inj cover

theorem full (n : Nat) :
    (symbols n).n=1280*n ∧ (symbols n).all.length=1280*n ∧ (symbols n).all.Nodup :=
  ⟨rfl,letters_size _,letters_nodup _⟩

def coded (s : Two.Config (Fin n)) := (compact s).map (code id)

def unpacked (w : List (Fin (1280*n))) : List (Cell (Fin n)) := w.map decode

def parse (w : List (Fin (1280*n))) : Option (Two.Config (Fin n)) := read (unpacked w)

def codedStep (p : Program (Fin n)) (w : List (Fin (1280*n))) :=
  (Track.step (controller p) (unpacked w)).map (code id)

theorem restored_word (w : List (Cell (Fin n))) : unpacked (w.map (code id))=w := by
  simp [unpacked,List.map_map,Function.comp_def,decode_code]

theorem unpacked_coded (s : Two.Config (Fin n)) : unpacked (coded s)=compact s :=
  restored_word _

theorem restore_config (s : Two.Config (Fin n)) : parse (coded s)=some s := by
  rw [parse,unpacked_coded,read_compact]

theorem compact_length (s : Two.Config (Fin n)) :
    (coded s).length≤2*max 1 (max s.x s.y) := by
  rw [coded,List.length_map]
  exact linear _

theorem execution (p : Program (Fin n)) (s : Two.Config (Fin n)) (k : Nat) :
    unpacked (iterateSource (codedStep p) (coded s) k)=
      iterateSource (Track.step (controller p)) (compact s) k := by
  have a (w : List (Fin (1280*n))) :
      unpacked (iterateSource (codedStep p) w k)=
        iterateSource (Track.step (controller p)) (unpacked w) k := by
    induction k generalizing w with
    | zero => rfl
    | succ k ih => rw [iterateSource,iterateSource,ih,codedStep,restored_word]
  rw [a,unpacked_coded]

theorem coded_correct (p : Program (Fin n)) (s : Two.Config (Fin n)) :
    Halts (codedStep p) (·=[]) (coded s) ↔ Halts (Two.step p) (Two.stopped p) s := by
  rw [←(compact_correct p s).2]
  apply exists_congr
  intro k
  rw [←execution]
  simp [unpacked]

theorem read_successor (p : Program (Fin n)) (s : Two.Config (Fin n))
    (h : ¬Two.stopped p s) :
    parse (iterateSource (codedStep p) (coded s) (duration p s (level s)))=some (Two.step p s) := by
  rw [parse,execution]
  exact successor _ _ _ (fits_compact s) h

end Rule30.DoubleRelay.Bobbin.Weave.Counter
