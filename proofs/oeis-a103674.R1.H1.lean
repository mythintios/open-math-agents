import OMAReductions.R_oeis_a103674_R1

/-! Each certificate gives the position of a ten-bit window in a factorial.
Positions count from the least significant bit, starting at zero. -/

namespace FactorialWindows

private theorem splitAtBit (n i : ℕ) :
    ∃ low : List ℕ, Nat.digits 2 n = low ++ Nat.digits 2 (n / 2^i) := by
  induction i generalizing n with
  | zero => exact ⟨[], by simp⟩
  | succ i ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨[], by simp⟩
    obtain ⟨low, hlow⟩ := ih (n / 2)
    refine ⟨n % 2 :: low, ?_⟩
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hz, hlow,
      Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    rfl

private theorem window (n i : ℕ) (h : n / 2^i % 1024 = 720) :
    (Nat.digits 2 720).reverse <:+: (Nat.digits 2 n).reverse := by
  let q := n / 2^i
  have hr : q % 1024 = 720 := h
  have hd := Nat.mod_add_div q 1024
  rw [hr] at hd
  have hword : 2 ^ (Nat.digits 2 720).length = 1024 := by decide +kernel
  have happ := Nat.digits_append_digits (b := 2) (n := 720) (m := q / 1024) (by decide)
  rw [hword, hd] at happ
  obtain ⟨low, hl⟩ := splitAtBit n i
  apply List.IsInfix.reverse
  refine ⟨low, Nat.digits 2 (q / 1024), ?_⟩
  rw [List.append_assoc, happ]
  exact hl.symm


private def offsets0 : Array ℕ := #[1452, 1303, 1420, 927, 1198, 4636, 1049, 1502, 2220, 3119, 2068, 830, 1168, 2684, 1376, 3044, 1771, 2032, 1510, 1969]
private def offsets1 : Array ℕ := #[1105, 1205, 1465, 942, 893, 1483, 4074, 1225, 1107, 1215, 3185, 1961, 857, 1570, 1613, 1082, 1228, 1156, 2131, 2081]
private def offsets2 : Array ℕ := #[6515, 923, 1695, 1093, 949, 1158, 917, 1399, 1040, 2004, 843, 3010, 2541, 1596, 1155, 1509, 2401, 3384, 1747, 4761]
private def offsets3 : Array ℕ := #[2052, 856, 1084, 1016, 1788, 1661, 3773, 991, 1701, 3736, 2445, 3309, 2143, 1111, 939, 867, 2293, 1368, 2537, 872]
private def offsets4 : Array ℕ := #[919, 1643, 3144, 875, 897, 1848, 889, 2694, 1177, 3096, 1111, 1465, 3753, 2323, 1413, 2389, 1607, 892, 2152, 4631]
private def offsets5 : Array ℕ := #[3845, 1062, 1176, 1276, 1581, 1360, 3609, 1601, 2959, 904, 983, 1247, 1776, 1189, 2513, 2950, 2246, 3401, 4123, 1093]
private def offsets6 : Array ℕ := #[4516, 1053, 1502, 955, 3345, 2303, 1457, 2282, 2806, 2787, 1550, 2829, 1078, 2875, 1475, 1135, 2827, 3992, 1279, 1444]
private def offsets7 : Array ℕ := #[1522, 5490, 3215, 936, 1700, 3309, 2617, 1246, 982, 942, 2035, 1796, 1241, 1829, 1030, 1410, 1601, 1166, 1110, 1592]
private def offsets8 : Array ℕ := #[1181, 955, 2483, 1181, 2591, 959, 1208, 1116, 1950, 993, 1910, 1203, 1921, 1350, 1673, 1463, 3487, 1141, 2816, 5363]
private def offsets9 : Array ℕ := #[988, 1216, 3185, 7014, 2676, 2121, 1017, 1034, 988, 2876, 2982, 1931, 984, 1604, 1309, 2370, 2536, 1121, 2356, 1092]
private def offsets10 : Array ℕ := #[1011, 1004, 1220, 1498, 1540, 2048, 1738, 1129, 1182, 1503, 4414, 1450, 1422, 2536, 2593, 1074, 1224, 3868, 1737, 2480]
private def offsets11 : Array ℕ := #[1371, 1381, 3205, 1053, 1025, 2701, 2850, 2162, 1234, 2319, 1044, 1122, 4921, 1504, 1354, 2076, 1704, 3515, 1218, 3329]
private def offsets12 : Array ℕ := #[4378, 4343, 2378, 1852, 1685, 2352, 2523, 1400, 3768, 1323, 2238, 1139, 1539, 1260, 4006, 1091, 1276, 1734, 2936, 1054]
private def offsets13 : Array ℕ := #[1480, 3053, 1356, 2347, 2018, 3205, 1261, 1399, 1218, 1260, 1201, 4954, 1226, 1710, 1577, 1490, 1089, 3074, 1072, 2818]
private def offsets14 : Array ℕ := #[2381, 1075, 1497, 2078, 3867, 1207, 1461, 1644, 1282, 1530, 4015, 3518, 2220, 1184, 2114, 2028, 1652, 1485, 2756, 1486]
private def offsets15 : Array ℕ := #[1857, 2934, 2630, 1396, 1395, 1898, 4174, 1535, 1866, 2253, 2664, 1128, 2114, 1794, 4480, 4553, 1710, 1113, 1457, 3425]
private def offsets16 : Array ℕ := #[3239, 4582, 3085, 4934, 2052, 1485, 1288, 1594, 1314, 3809, 2765, 1440, 2244, 1168, 1204, 2405, 3070, 1857, 1882, 1521]
private def offsets17 : Array ℕ := #[1351, 3195, 1135, 1345, 1252, 1197, 3287, 2776, 1289, 1722, 2152, 4948, 1369, 5316, 1351, 1366, 2502, 1687, 2611, 1752]
private def offsets18 : Array ℕ := #[1471, 2155, 1487, 1612, 2131, 1624, 4268, 1380, 4754, 1351, 2885, 1386, 1203, 4658, 1208, 2643, 3178, 6378, 1799, 5390]
private def offsets19 : Array ℕ := #[1490, 2151, 1386, 1922, 1262, 2059, 1636, 2019, 2120, 1698, 1337, 1185, 1815, 2827, 4201, 3675, 2032, 2446, 2270, 1527]
private def offsets20 : Array ℕ := #[1218, 1883, 1315, 3443, 1196, 1290, 1364, 1502, 2858, 3317, 2317, 2988, 1637, 1418, 1703, 2010, 1749, 3237, 1455, 2242]
private def offsets21 : Array ℕ := #[2138, 1852, 2386, 1502, 2027, 1807, 2534, 2205, 1368, 2022, 1235, 2208, 1420, 1587, 1868, 4589, 2874, 2220, 3128, 2366]
private def offsets22 : Array ℕ := #[2769, 1377, 1888, 2384, 2049, 1240, 1916, 1504, 2248, 3168, 1620, 2055, 2080, 1575, 1591, 2923, 5095, 3213, 1812, 1307]
private def offsets23 : Array ℕ := #[3939, 1491, 3999, 3271, 1590, 1429, 2187, 1326, 1958, 1975, 3146, 1368, 1561, 1492, 1987, 4125, 3559, 3433, 1554, 5753]
private def offsets24 : Array ℕ := #[1289, 1649, 2309, 1581, 1441, 1541, 1726, 1630, 1490, 2032, 2328, 1565, 2891, 2683, 1366, 1780, 2703, 1894, 4216, 3840]
private def offsets25 : Array ℕ := #[1506, 2088, 1623, 1810, 2758, 2150, 1885, 1349, 2708, 3620, 1752, 3788, 2661, 2446, 3442, 2929, 1309, 3907, 1337, 1328]
private def offsets26 : Array ℕ := #[3386, 1545, 2442, 1486, 2337, 1435, 1818, 2832, 3055, 1396, 1548, 1693, 1455, 2678, 1421, 1476, 2164, 4350, 1757, 1404]
private def offsets27 : Array ℕ := #[1339, 5028, 4770, 1453, 1876, 1376, 1767, 2157, 2288, 4133, 3670, 1772, 5486, 1347, 6677, 4809, 1668, 2766, 2128, 3305]
private def offsets28 : Array ℕ := #[1899, 1820, 4374, 1607, 2407, 1378, 1704, 1495, 2645, 2519, 1362, 1523, 2124, 4836, 2772, 1811, 3401, 2588, 1746, 1452]
private def offsets29 : Array ℕ := #[2355, 1543, 1469, 1938, 1461, 3597, 2257, 3299, 1908, 2213, 2385, 1951, 4140, 1610, 5849, 1479, 3824, 1755, 2033, 1725]
private def offsets30 : Array ℕ := #[2607, 1629, 4744, 4532, 1846, 2524, 1460, 2257, 1439, 1505, 1463, 1673, 6844, 1863, 2307, 2916, 1449, 1925, 1705, 3153]
private def offsets31 : Array ℕ := #[3496, 5055, 2025, 1818, 2422, 1659, 1740, 3366, 1641, 4396, 1482, 1521, 1812, 1747, 1524, 4542, 2786, 2275, 5326, 1926]
private def offsets32 : Array ℕ := #[2328, 1780, 1498, 2412, 3396, 2895, 2717, 1552, 2523, 1442, 1585, 1569, 4133, 3146, 2070, 4488, 1484, 4061, 4869, 4649]
private def offsets33 : Array ℕ := #[3137, 1966, 1568, 2148, 2249, 2074, 1647, 1663, 1498, 1898, 3294, 2816, 1817, 3108, 1987, 5031, 1487, 2644, 3204, 2726]
private def offsets34 : Array ℕ := #[2242, 4099, 1810, 1989, 2052, 1831, 1764, 1546, 1944, 2191, 1482, 2741, 4623, 1519, 1778, 2656, 1520, 1646, 2134, 1802]
private def blocks : Array (Array ℕ) := #[offsets0, offsets1, offsets2, offsets3, offsets4, offsets5, offsets6, offsets7, offsets8, offsets9, offsets10, offsets11, offsets12, offsets13, offsets14, offsets15, offsets16, offsets17, offsets18, offsets19, offsets20, offsets21, offsets22, offsets23, offsets24, offsets25, offsets26, offsets27, offsets28, offsets29, offsets30, offsets31, offsets32, offsets33, offsets34]

private def offset (i : ℕ) := ((blocks[i/20]?.getD #[])[i%20]?).getD 0

private def Valid (i : ℕ) : Prop :=
  offset i ≤ 7014 ∧ (803+i).factorial / 2^(offset i) % 1024 = 720

private instance (i : ℕ) : Decidable (Valid i) := by unfold Valid; infer_instance
private def BlockOK (b : ℕ) := ∀ j : Fin 20, Valid (20*b+j.val)
private instance (b : ℕ) : Decidable (BlockOK b) := by unfold BlockOK; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked0 : BlockOK 0 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked1 : BlockOK 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked2 : BlockOK 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked3 : BlockOK 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked4 : BlockOK 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked5 : BlockOK 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked6 : BlockOK 6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked7 : BlockOK 7 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked8 : BlockOK 8 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked9 : BlockOK 9 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked10 : BlockOK 10 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked11 : BlockOK 11 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked12 : BlockOK 12 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked13 : BlockOK 13 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked14 : BlockOK 14 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked15 : BlockOK 15 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked16 : BlockOK 16 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked17 : BlockOK 17 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked18 : BlockOK 18 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked19 : BlockOK 19 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked20 : BlockOK 20 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked21 : BlockOK 21 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked22 : BlockOK 22 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked23 : BlockOK 23 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked24 : BlockOK 24 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked25 : BlockOK 25 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked26 : BlockOK 26 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked27 : BlockOK 27 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked28 : BlockOK 28 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked29 : BlockOK 29 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked30 : BlockOK 30 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked31 : BlockOK 31 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked32 : BlockOK 32 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked33 : BlockOK 33 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked34 : BlockOK 34 := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem blocks_ok (b : Fin 35) : BlockOK b.val := by
  fin_cases b
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34

theorem bounded_window (n : ℕ) (hlo : 802 < n) (hhi : n ≤ 1500) :
    ∃ i ≤ 7014, n.factorial / 2^i % 1024 = 720 := by
  let k := n - 803
  let b : Fin 35 := ⟨k/20, by dsimp [k]; omega⟩
  let j : Fin 20 := ⟨k%20, Nat.mod_lt _ (by decide)⟩
  have h := blocks_ok b j
  have he : 20*b.val+j.val = k := by dsimp [b,j]; omega
  rw [he] at h
  obtain ⟨hpos, hbits⟩ := h
  have hn : 803 + k = n := by dsimp [k]; omega
  rw [hn] at hbits
  exact ⟨_, hpos, hbits⟩

theorem range_result : OMA.R_oeis_a103674_R1.H1 := by
  intro n hlo hhi
  obtain ⟨i, _, h⟩ := bounded_window n hlo hhi
  exact window _ i h

end FactorialWindows

theorem OMA.solution : OMA.R_oeis_a103674_R1.H1 := FactorialWindows.range_result
